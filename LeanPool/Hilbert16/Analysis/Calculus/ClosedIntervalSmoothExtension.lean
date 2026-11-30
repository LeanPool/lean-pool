/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import LeanPool.Hilbert16.Analysis.Calculus.ScalarBorelJet

/-!
# Smooth extension from a closed real interval

Source: agent expansion of the neighborhood-regularity step in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213.
DAG node: `G11D_ClosedIntervalSmoothExtension`.

Mathlib's `ContDiffAt ℝ ∞` allows the neighborhood to depend on the finite order.
Consequently it does not imply smoothness of the SAME total function on an open
neighborhood. This extension lemma preserves its restriction to the closed interval.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Extend a scalar function smooth at every point of a nondegenerate closed interval.

Source: agent-written completion of the source-edge smoothness interface, §2.2,
lines 209–213. DAG node: `G11D_ClosedIntervalSmoothExtension`.

Proof: At each endpoint, the hypothesis gives a well-defined jet of every finite
order, with the derivatives continuous from inside the interval. Construct a globally
smooth realization of each jet as follows. Fix a smooth compactly supported real bump
χ that is one near zero. For prescribed jet values a_n put
u_n(x) = (a_n/n!) x^n χ(x/ε_n). Choose 0 < ε_n ≤ 2^(-n) so small that, for all k < n,
the supremum of |u_n^(k)| is at most 2^(-n). This is possible because scaling gives
the bound C_(n,k) |a_n/n!| ε_n^(n-k), and there are only finitely many k < n.
The term n=0 requires no smallness condition. For any fixed derivative order k,
the tail n>k has a summable uniform bound; the finitely many other terms have bounded
derivatives by compact support. Mathlib's `contDiff_tsum` applied at every finite order
therefore makes the sum smooth. Uniform convergence of the differentiated series
identifies its k-th derivative at zero with a_k: near zero the cutoff of each term
is constant, so only n=k contributes to that derivative.

Apply this construction to the jets of f at a and b, obtaining g_a and g_b with jets
at zero. Define g(x)=g_a(x-a) for x<a, g(x)=f(x) for a≤x≤b, and g(x)=g_b(x-b) for x>b.
It is smooth off the two joins. At each join prove by induction on k that the k-th
piecewise derivative exists and is continuous: both one-sided limits are the same
prescribed k-th jet; for the next derivative the two one-sided difference quotients
agree with the prescribed (k+1)-st jet. The latter follows from the mean value theorem
and continuity of the next derivative on each side. Every finite order is thus
continuous at the joins. This proves global smoothness and the required exact equality
on [a,b]. No smoothness of the original total function outside [a,b] is claimed. -/
theorem closedIntervalSmoothExtension (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  classical
  obtain ⟨ga, hga, hja⟩ := scalarBorelJet a (fun n ↦ iteratedDeriv n f a)
  obtain ⟨gb, hgb, hjb⟩ := scalarBorelJet b (fun n ↦ iteratedDeriv n f b)
  let F : ℕ → ℝ → ℝ := fun n x ↦
    if x ≤ a then iteratedDeriv n ga x
    else if x ≤ b then iteratedDeriv n f x else iteratedDeriv n gb x
  have Fa (n : ℕ) : F n a = iteratedDeriv n f a := by simp [F, hja]
  have Fb (n : ℕ) : F n b = iteratedDeriv n f b := by
    simp [F, not_le.mpr hab]
  have hj (u : ℝ → ℝ) (x : ℝ) (hu : ContDiffAt ℝ ∞ u x) (n : ℕ) :
      ContDiffAt ℝ ∞ (iteratedDeriv n u) x := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  have hd (u : ℝ → ℝ) (x : ℝ) (hu : ContDiffAt ℝ ∞ u x) (n : ℕ) :
      HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u x) x := by
    rw [iteratedDeriv_succ]
    exact ((hj u x hu n).differentiableAt (by simp)).hasDerivAt
  -- The endpoint derivatives already exist on each side, so their union replaces
  -- the mean-value argument in the informal proof above.
  have hD (n : ℕ) (x : ℝ) : HasDerivAt (F n) (F (n + 1) x) x := by
    rcases lt_trichotomy x a with hxa | hxa | hax
    · have he : F n =ᶠ[nhds x] iteratedDeriv n ga := by
        filter_upwards [eventually_lt_nhds hxa] with y hy
        simp [F, hy.le]
      simpa [F, hxa.le] using (hd ga x hga.contDiffAt n).congr_of_eventuallyEq he
    · subst x
      have hleft : HasDerivWithinAt (F n) (iteratedDeriv (n + 1) f a) (Iic a) a := by
        rw [← hja (n + 1)]
        apply (hd ga a hga.contDiffAt n).hasDerivWithinAt.congr
        · intro y hy
          simp [F, show y ≤ a from hy]
        · simp [F]
      have he : F n =ᶠ[nhdsWithin a (Ici a)] iteratedDeriv n f := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds] with y hy hyb
        by_cases hya : y ≤ a
        · have heq : y = a := le_antisymm hya hy
          subst y
          exact Fa n
        · simp [F, hya, hyb.le]
      have hright : HasDerivWithinAt (F n) (iteratedDeriv (n + 1) f a) (Ici a) a :=
        (hd f a (hf a ⟨le_rfl, hab.le⟩) n).hasDerivWithinAt.congr_of_eventuallyEq he (Fa n)
      rw [Fa]
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rcases lt_trichotomy x b with hxb | hxb | hbx
      · have he : F n =ᶠ[nhds x] iteratedDeriv n f := by
          filter_upwards [eventually_gt_nhds hax, eventually_lt_nhds hxb] with y hay hyb
          simp [F, not_le.mpr hay, hyb.le]
        simpa [F, not_le.mpr hax, hxb.le] using
          (hd f x (hf x ⟨hax.le, hxb.le⟩) n).congr_of_eventuallyEq he
      · subst x
        have he : F n =ᶠ[nhdsWithin b (Iic b)] iteratedDeriv n f := by
          filter_upwards [self_mem_nhdsWithin,
            (eventually_gt_nhds hab).filter_mono nhdsWithin_le_nhds] with y hy hay
          simp [F, not_le.mpr hay, show y ≤ b from hy]
        have hleft : HasDerivWithinAt (F n) (iteratedDeriv (n + 1) f b) (Iic b) b :=
          (hd f b (hf b ⟨hab.le, le_rfl⟩) n).hasDerivWithinAt.congr_of_eventuallyEq he (Fb n)
        have hright : HasDerivWithinAt (F n) (iteratedDeriv (n + 1) f b) (Ici b) b := by
          rw [← hjb (n + 1)]
          apply (hd gb b hgb.contDiffAt n).hasDerivWithinAt.congr
          · intro y hy
            by_cases hyb : y ≤ b
            · have heq : y = b := le_antisymm hyb hy
              subst y
              exact (Fb n).trans (hjb n).symm
            · simp [F, not_le.mpr (hab.trans_le hy), hyb]
          · exact (Fb n).trans (hjb n).symm
        rw [Fb]
        simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
      · have he : F n =ᶠ[nhds x] iteratedDeriv n gb := by
          filter_upwards [eventually_gt_nhds hbx] with y hby
          simp [F, not_le.mpr (hab.trans hby), not_le.mpr hby]
        simpa [F, not_le.mpr hax, not_le.mpr hbx] using
          (hd gb x hgb.contDiffAt n).congr_of_eventuallyEq he
  have hreg (k n : ℕ) : ContDiff ℝ k (F n) := by
    induction k generalizing n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x ↦ (hD n x).continuousAt))
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hD n x).differentiableAt, by simp, ?_⟩
      have he : deriv (F n) = F (n + 1) := funext fun x ↦ (hD n x).deriv
      rw [he]
      exact ih (n + 1)
  refine ⟨F 0, contDiff_infty.mpr (fun k ↦ hreg k 0), ?_⟩
  intro x hx
  by_cases hxa : x ≤ a
  · have heq : x = a := le_antisymm hxa hx.1
    subst x
    simpa using Fa 0
  · simp [F, hxa, hx.2]

end Hilbert16
