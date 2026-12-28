/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvE
public import LeanPool.MandelbrotLocalConnectivity.WxA
public import LeanPool.MandelbrotLocalConnectivity.WvJ

/-!
# Marks of rays, and the trees of the Wave Lemma

`notes-review/WaveBd-blueprint.md`, sections B and C: the definitions that the packages C2, D4 and
E share.

* `Rm c r Q h θ x`: the ray `θ`, seen through `r ∘ Q` on the strip `S h`, ends at the point `x` of
  the lower line. `Rm.shift`: the marks of a ray are invariant under the deck group.
* `IsT`: the fat and the thin trees in a bush. `WaveLem`: the statement of the Wave Lemma (C2).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open scoped ENNReal

/--
the ray `θ`, seen through `r ∘ Q`, ends at the point `x` of the lower line. **The marks run
AGAINST the angles** (the lower line is at `K`, so `Re` increases clockwise around `K`; disc: `P z
= exp (-2πiz)`, the ray `θ` ends at `-θ`):
the interval over the angles between `I.1 < I.2` is `(u, v)`, where `u` is the mark of `I.2` and
`v` the mark of `I.1`
-/
def Rm (c : ℂ) (r Q : ℂ → ℂ) (h θ x : ℝ) : Prop :=
  ∃ ε > 0,
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Ioo 0 ε) ∧
        (∀ s ∈ Ioo 0 ε, g s ∈ S h ∧ r (Q (g s)) = Rb c θ s) ∧ Tendsto g (𝓝[>] 0) (𝓝 (x : ℂ))

/--
the trees in the bush `a`: `k = l + 1`, `M = n (l-1)` (fat), or `k = l + 2`, `M = n (l+1)` (thin)
-/
def IsT (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (l a k M i₀ : ℕ) (T : Set ℂ) :
    Prop :=
  (k = l + 1 ∧ M = n (l - 1) ∨ k = l + 2 ∧ M = n (l + 1)) ∧
    (i₀ + 1) % n (l - 1) = a % n (l - 1) ∧
      T = Tre c (n k) (t k) (t' k) (y k) (y' k) M i₀ (Bsh c (n (l - 1)) (n l) a)

/--
**C2 = W5, the Wave Lemma** ([W], Theorem B), in the bounded tower only. `N = 2 n k / n (l-1) ≤ 2
b³`.
-/
def WaveLem : Prop :=
  ∀ (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (K : ℕ → Set ℂ),
    Lvs b c n t t' ρ y →
      ∀ l a,
        1 ≤ l →
          Nst c (l + 3) n t t' y y' K →
            ∀ U Y pr fs is,
              Low c n l a U Y pr fs is →
                ∀ k M i₀ T,
                  IsT c n t t' y y' l a k M i₀ T →
                    ∀ h Q,
                      AC (Y 0 ∩ pr 0 ⁻¹' T) (U 0 \ (Y 0 ∩ pr 0 ⁻¹' T)) Q h →
                        ∀ i < n k,
                          i % M = i₀ % M →
                            ∀ d u v,
                              Rm c (pr 0) Q h (sd (n k) (t k) (t' k) i d).2 u →
                                Rm c (pr 0) Q h (sd (n k) (t k) (t' k) i d).1 v →
                                  u < v →
                                    v < u + 1 →
                                      ∀ w,
                                        Wat c n (l - 1) w →
                                          om h u v ≤
                                            ENNReal.ofReal
                                              (2 ^ (2 * (n k / n (l - 1)) + 1) * w +
                                                  24 * (2 * (n k / n (l - 1)) : ℕ) +
                                                52)

/-- the marks of a ray are invariant under the deck group -/
lemma Rm.shift {c : ℂ} {r Q : ℂ → ℂ} {h θ x : ℝ} (hQ : ∀ z ∈ S h, Q (z + 1) = Q z)
    (H : Rm c r Q h θ x) (k : ℤ) : Rm c r Q h θ (x + k) :=
  by
  obtain ⟨ε, h1, g, h2, h3, h4⟩ := H
  refine
    ⟨ε, h1, fun s => g s + k, h2.add continuousOn_const, fun s hs =>
      ⟨add_mem (h3 s hs).1 k, ?_⟩, ?_⟩
  · rw [per_int hQ k _ (h3 s hs).1]; exact (h3 s hs).2
  · push_cast; exact h4.add_const _

end MLC.Wv
