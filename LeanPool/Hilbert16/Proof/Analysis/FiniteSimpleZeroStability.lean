/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Stability of finitely many simple real zeros

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1, line 303, and
§3.3, line 355. DAG node: `C07_FiniteSimpleZeroStability`.

The source uses preservation of finitely many simple zeros under sufficiently small `C¹`
perturbations. This module states that scalar fact with fixed disjoint closed intervals and
one common error tolerance. Its proof is the elementary expansion recorded in the DAG;
the manuscript invokes this step without giving the quantitative interval construction.
-/

@[expose] public section

namespace Hilbert16

private theorem uniqueSimpleZero_of_endpoint_derivative_signs
    {F : ℝ → ℝ} {l u : ℝ} (hlu : l < u) (hc : ContinuousOn F (Set.Icc l u))
    (hsign : (F l < 0 ∧ 0 < F u ∧ ∀ x ∈ Set.Icc l u, 0 < deriv F x) ∨
      (0 < F l ∧ F u < 0 ∧ ∀ x ∈ Set.Icc l u, deriv F x < 0)) :
    ∃ q ∈ Set.Ioo l u, F q = 0 ∧ deriv F q ≠ 0 ∧
      ∀ y ∈ Set.Icc l u, F y = 0 → y = q := by
  have hex : ∃ q ∈ Set.Icc l u, F q = 0 := by
    rcases hsign with ⟨hfl, hfu, _⟩ | ⟨hfl, hfu, _⟩
    · exact intermediate_value_Icc hlu.le hc ⟨hfl.le, hfu.le⟩
    · exact intermediate_value_Icc' hlu.le hc ⟨hfu.le, hfl.le⟩
  have hinj : Set.InjOn F (Set.Icc l u) := by
    rcases hsign with ⟨_, _, hs⟩ | ⟨_, _, hs⟩
    · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
        (fun x hx ↦ hs x (interior_subset hx))).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
        (fun x hx ↦ hs x (interior_subset hx))).injOn
  have hnends : F l ≠ 0 ∧ F u ≠ 0 := by
    rcases hsign with ⟨hfl, hfu, _⟩ | ⟨hfl, hfu, _⟩
    · exact ⟨hfl.ne, hfu.ne'⟩
    · exact ⟨hfl.ne', hfu.ne⟩
  have hdne : ∀ x ∈ Set.Icc l u, deriv F x ≠ 0 := by
    rcases hsign with ⟨_, _, hs⟩ | ⟨_, _, hs⟩
    · exact fun x hx ↦ (hs x hx).ne'
    · exact fun x hx ↦ (hs x hx).ne
  rcases hex with ⟨q, hq, hqzero⟩
  refine ⟨q, ⟨?_, ?_⟩, hqzero, hdne q hq, ?_⟩
  · apply lt_of_le_of_ne hq.1
    intro heq
    apply hnends.1
    simpa [heq] using hqzero
  · apply lt_of_le_of_ne hq.2
    intro heq
    apply hnends.2
    simpa [heq] using hqzero
  · intro y hy hyzero
    exact hinj hy hq (hyzero.trans hqzero.symm)

/-- Finitely many specified simple interior zeros persist under a common `C¹` error bound.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1, line 303, and
§3.3, line 355; `coord/PROOF_ROUTE.md`, Section 3, items 1 and 3.
This is DAG node `C07_FiniteSimpleZeroStability`.

The endpoints `l`, `u` and positive tolerance `ε` are chosen before the competing function
`F`. Each closed interval lies strictly inside `[a,b]`, contains its specified original
zero in its interior, and is disjoint from every other selected interval. For every
admissible `F`, the selected zero lies in the interval's interior and is its unique zero
on the entire closed interval. Other zeros outside these intervals are allowed.

The neighborhoods witnessing `C¹` regularity of `f` and `F` may differ. Derivatives are
the ambient real derivatives, and each error supremum is the `sSup` of the indicated real
image set. These sets are nonempty and bounded because `[a,b]` is nonempty and compact and
the errors are continuous there. No positivity of `a`, ordering of the selected roots,
or global regularity outside the specified neighborhoods is required.

Proof, following the eleven steps of the DAG node:

1. If `K = 0`, take the empty endpoint and root families and `ε = 1`. All indexed
   conclusions and injectivity conditions are vacuous. In the remaining steps `K > 0`.

2. Choose the open neighborhood `U` in `hf`. `ContDiffOn.continuousOn` gives continuity
   of `f` on `U`, and `ContDiffOn.continuousOn_deriv_of_isOpen` gives continuity of its
   ambient derivative there. Restrict both to `[a,b]` and later to its closed subintervals.
   Openness also ensures ordinary differentiability at every point of `[a,b]`.

3. Put `cᵢ = |f'(p i)| > 0`. Continuity of `f'` within `[a,b]` at `p i` gives `δᵢ > 0`
   such that `x ∈ [a,b]` and `|x - p i| < δᵢ` imply `|f'(x) - f'(p i)| < cᵢ/2`.
   Thus `f'(x) > cᵢ/2` if `f'(p i) > 0`, and `f'(x) < -cᵢ/2` otherwise.

4. Let `D` consist of all `δᵢ`, `p i - a`, `b - p i`, and `|p i - p j|` for `i ≠ j`.
   This is a nonempty finite set of positive reals. Its positive minimum `m` exists by
   induction using binary minimum. Set `r = m/4`, `l i = p i - r`, `u i = p i + r` and
   `Jᵢ = [l i,u i]`. The boundary distances give `a < l i < p i < u i < b`.
   Every `x ∈ Jᵢ` has `|x - p i| ≤ r < δᵢ`, so step 3 holds throughout `Jᵢ`.
   Distinct centers have distance at least `m > 2*r`; a point in two intervals would
   contradict this by the triangle inequality. Hence the closed intervals are disjoint.
   For `K = 1`, the first three kinds of entries still make `D` nonempty.

5. The intervals are convex. If `f'(p i) > 0`, continuity and the positive derivative
   margin allow `strictMonoOn_of_deriv_pos` to give strict monotonicity of `f` on `Jᵢ`.
   Since `f(p i) = 0`, this gives `f(l i) < 0 < f(u i)`. If `f'(p i) < 0`, apply that
   same theorem to `-f`, using `ContinuousOn.neg` and `deriv.neg`; then
   `f(l i) > 0 > f(u i)`. In both cases the two endpoint values are nonzero.

6. Let `d` be the positive minimum of all `|f(l i)|`, `|f(u i)|`, and `cᵢ/2`.
   This finite collection is nonempty because `K > 0`. Take `ε = d/2 > 0`.
   Then `ε ≤ |f(l i)|/2`, `ε ≤ |f(u i)|/2`, and `ε ≤ cᵢ/4` for every `i`.
   These choices have been made entirely from `f` and the specified roots.

7. Fix an admissible `F` and its open neighborhood. The same continuity theorems give
   continuity of `F` and `F'` on `[a,b]`. Differences and absolute values are continuous,
   so both error functions are continuous on this nonempty compact interval.
   `IsCompact.sSup_lt_iff_of_continuous` converts the two supremum hypotheses into
   `|F(x) - f(x)| < ε` and `|F'(x) - f'(x)| < ε` at every `x ∈ [a,b]`.

8. At either endpoint `t` of `Jᵢ`, `|F(t) - f(t)| < ε ≤ |f(t)|/2` preserves the strict
   sign of `f(t)`. Throughout `Jᵢ`, if `f'(p i) > 0`, then
   `F'(x) > f'(x) - ε > cᵢ/2 - ε ≥ cᵢ/4 > 0`. In the negative case,
   `F'(x) < f'(x) + ε < -cᵢ/2 + ε ≤ -cᵢ/4 < 0`.
   Consequently `|F'(x)| > cᵢ/4` throughout the closed interval.

9. In the negative-derivative case, `F(u i) < 0 < F(l i)`, so the descending-endpoint
   intermediate value theorem `intermediate_value_Icc'` gives a zero `q i` in `Jᵢ`.
   In the positive-derivative case apply that theorem to the continuous function `-F`.
   Its zero is also a zero of `F`. Strict endpoint signs exclude both endpoints, so
   `q i ∈ (l i,u i)` in either case.

10. By step 8 and `strictMonoOn_of_deriv_pos`, either `F` or `-F` is strictly monotone
    on the whole closed interval `Jᵢ`; for `-F` again use `ContinuousOn.neg` and
    `deriv.neg`. Strict monotonicity gives injectivity on that interval. Thus every
    zero `y ∈ Jᵢ` equals `q i`, including the exclusion of any endpoint zero.

11. At `q i`, step 8 gives `|F'(q i)| > cᵢ/4 > 0`, proving simplicity. Select these
    finitely many roots simultaneously. Equality of roots with different indices would
    put a point in two disjoint closed intervals. Therefore the selected root family
    is injective, and all its members lie in `(a,b)`.
-/
theorem finiteSimpleZeroStability
    (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : ∃ U : Set ℝ,
      IsOpen U ∧ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ 1 f U)
    (K : ℕ) (p : Fin K → ℝ) (hp_injective : Function.Injective p)
    (hp_interior : ∀ i, p i ∈ Set.Ioo a b)
    (hp_zero : ∀ i, f (p i) = 0)
    (hp_simple : ∀ i, deriv f (p i) ≠ 0) :
    ∃ (l u : Fin K → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ i, a < l i ∧ l i < p i ∧ p i < u i ∧ u i < b) ∧
      (∀ i j, i ≠ j → Disjoint (Set.Icc (l i) (u i)) (Set.Icc (l j) (u j))) ∧
      ∀ F : ℝ → ℝ,
        (∃ V : Set ℝ, IsOpen V ∧ Set.Icc a b ⊆ V ∧ ContDiffOn ℝ 1 F V) →
        sSup ((fun x ↦ |F x - f x|) '' Set.Icc a b) < ε →
        sSup ((fun x ↦ |deriv F x - deriv f x|) '' Set.Icc a b) < ε →
        ∃ q : Fin K → ℝ,
          Function.Injective q ∧
          ∀ i, q i ∈ Set.Ioo (l i) (u i) ∧
            F (q i) = 0 ∧ deriv F (q i) ≠ 0 ∧
            ∀ y ∈ Set.Icc (l i) (u i), F y = 0 → y = q i := by
  classical
  by_cases hK : K = 0
  · subst K
    refine ⟨Fin.elim0, Fin.elim0, 1, zero_lt_one, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro F hF h₀ h₁
      exact ⟨Fin.elim0, (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i)⟩
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  rcases hf with ⟨U, hU, hIU, hf⟩
  have hfc : ContinuousOn f (Set.Icc a b) := hf.continuousOn.mono hIU
  have hdc : ContinuousOn (deriv f) (Set.Icc a b) :=
    (hf.continuousOn_deriv_of_isOpen hU le_rfl).mono hIU
  have hpI (i : Fin K) : p i ∈ Set.Icc a b :=
    ⟨(hp_interior i).1.le, (hp_interior i).2.le⟩
  have hδ (i : Fin K) : ∃ δ > 0, ∀ x ∈ Set.Icc a b,
      |x - p i| < δ → |deriv f x - deriv f (p i)| < |deriv f (p i)| / 2 := by
    have hc := Metric.continuousWithinAt_iff.mp (hdc (p i) (hpI i))
      (|deriv f (p i)| / 2) (half_pos (abs_pos.mpr (hp_simple i)))
    simpa only [Real.dist_eq] using hc
  choose δ hδpos hδ using hδ
  let bounds : Fin K × Fin K → ℝ := fun ij ↦
    min (δ ij.1) (min (p ij.1 - a) (min (b - p ij.1)
      (if ij.1 = ij.2 then 1 else |p ij.1 - p ij.2|)))
  have hbpos (ij : Fin K × Fin K) : 0 < bounds ij := by
    dsimp [bounds]
    refine lt_min (hδpos ij.1) (lt_min (sub_pos.mpr (hp_interior ij.1).1)
      (lt_min (sub_pos.mpr (hp_interior ij.1).2) ?_))
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun he ↦ h (hp_injective he)))
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty bounds
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun ij _ ↦ hbpos ij)
  have hmb (i j : Fin K) : m ≤ δ i ∧ m ≤ p i - a ∧ m ≤ b - p i ∧
      m ≤ (if i = j then 1 else |p i - p j|) := by
    have hh : m ≤ bounds (i, j) := Finset.inf'_le _ (Finset.mem_univ (i, j))
    simpa only [bounds, le_min_iff] using hh
  let l : Fin K → ℝ := fun i ↦ p i - m / 4
  let u : Fin K → ℝ := fun i ↦ p i + m / 4
  have hedges (i : Fin K) : a < l i ∧ l i < p i ∧ p i < u i ∧ u i < b := by
    have h := hmb i i
    dsimp [l, u]
    constructor <;> [linarith; skip]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsub (i : Fin K) : Set.Icc (l i) (u i) ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨(hedges i).1.le.trans hx.1, hx.2.trans (hedges i).2.2.2.le⟩
  have hnear (i : Fin K) (x : ℝ) (hx : x ∈ Set.Icc (l i) (u i)) :
      |x - p i| ≤ m / 4 := by
    dsimp [l, u] at hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmargin (i : Fin K) (x : ℝ) (hx : x ∈ Set.Icc (l i) (u i)) :
      |deriv f x - deriv f (p i)| < |deriv f (p i)| / 2 := by
    apply hδ i x (hsub i hx)
    have hh := (hmb i i).1
    have hn := hnear i x hx
    linarith
  have hdisj (i j : Fin K) (hij : i ≠ j) :
      Disjoint (Set.Icc (l i) (u i)) (Set.Icc (l j) (u j)) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hsep := (hmb i j).2.2.2
    simp only [hij, ite_false] at hsep
    have hi := hnear i x hxi
    have hj := hnear j x hxj
    have ht := abs_sub_le (p i) x (p j)
    rw [abs_sub_comm (p i) x] at ht
    linarith
  have hends (i : Fin K) :
      (0 < deriv f (p i) ∧ f (l i) < 0 ∧ 0 < f (u i)) ∨
      (deriv f (p i) < 0 ∧ 0 < f (l i) ∧ f (u i) < 0) := by
    have he := hedges i
    have hlu : l i < u i := he.2.1.trans he.2.2.1
    have hl : l i ∈ Set.Icc (l i) (u i) := ⟨le_rfl, hlu.le⟩
    have hu : u i ∈ Set.Icc (l i) (u i) := ⟨hlu.le, le_rfl⟩
    have hp : p i ∈ Set.Icc (l i) (u i) := ⟨he.2.1.le, he.2.2.1.le⟩
    rcases lt_or_gt_of_ne (hp_simple i) with hn | hp'
    · have hmono : StrictAntiOn f (Set.Icc (l i) (u i)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) (hfc.mono (hsub i)) (by
          intro x hx
          have hd := (abs_lt.mp (hmargin i x (interior_subset hx))).2
          rw [abs_of_neg hn] at hd
          linarith)
      right
      have hleft := hmono hl hp he.2.1
      have hright := hmono hp hu he.2.2.1
      rw [hp_zero i] at hleft hright
      exact ⟨hn, hleft, hright⟩
    · have hmono : StrictMonoOn f (Set.Icc (l i) (u i)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (hfc.mono (hsub i)) (by
          intro x hx
          have hd := (abs_lt.mp (hmargin i x (interior_subset hx))).1
          rw [abs_of_pos hp'] at hd
          linarith)
      left
      have hleft := hmono hl hp he.2.1
      have hright := hmono hp hu he.2.2.1
      rw [hp_zero i] at hleft hright
      exact ⟨hp', hleft, hright⟩
  let tol : Fin K → ℝ := fun i ↦
    min (|f (l i)| / 2) (min (|f (u i)| / 2) (|deriv f (p i)| / 4))
  have htpos (i : Fin K) : 0 < tol i := by
    have hdp : 0 < |deriv f (p i)| / 4 := div_pos (abs_pos.mpr (hp_simple i)) (by norm_num)
    rcases hends i with ⟨_, hl, hu⟩ | ⟨_, hl, hu⟩
    · exact lt_min (half_pos (abs_pos.mpr hl.ne))
        (lt_min (half_pos (abs_pos.mpr hu.ne')) hdp)
    · exact lt_min (half_pos (abs_pos.mpr hl.ne'))
        (lt_min (half_pos (abs_pos.mpr hu.ne)) hdp)
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty tol
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ htpos i)
  have hεle (i : Fin K) : ε ≤ |f (l i)| / 2 ∧ ε ≤ |f (u i)| / 2 ∧
      ε ≤ |deriv f (p i)| / 4 := by
    have hh : ε ≤ tol i := Finset.inf'_le _ (Finset.mem_univ i)
    simpa only [tol, le_min_iff] using hh
  refine ⟨l, u, ε, hε, hedges, hdisj, ?_⟩
  intro F hF hval hder
  rcases hF with ⟨V, hV, hIV, hF⟩
  have hFc : ContinuousOn F (Set.Icc a b) := hF.continuousOn.mono hIV
  have hFdc : ContinuousOn (deriv F) (Set.Icc a b) :=
    (hF.continuousOn_deriv_of_isOpen hV le_rfl).mono hIV
  have hv : ∀ x ∈ Set.Icc a b, |F x - f x| < ε :=
    (isCompact_Icc.sSup_lt_iff_of_continuous (Set.nonempty_Icc.mpr hab.le)
      ((hFc.sub hfc).abs) ε).mp hval
  have hd : ∀ x ∈ Set.Icc a b, |deriv F x - deriv f x| < ε :=
    (isCompact_Icc.sSup_lt_iff_of_continuous (Set.nonempty_Icc.mpr hab.le)
      ((hFdc.sub hdc).abs) ε).mp hder
  have hlocal (i : Fin K) : ∃ q ∈ Set.Ioo (l i) (u i), F q = 0 ∧ deriv F q ≠ 0 ∧
      ∀ y ∈ Set.Icc (l i) (u i), F y = 0 → y = q := by
    have he := hedges i
    have hlu : l i < u i := he.2.1.trans he.2.2.1
    have hl : l i ∈ Set.Icc (l i) (u i) := ⟨le_rfl, hlu.le⟩
    have hu : u i ∈ Set.Icc (l i) (u i) := ⟨hlu.le, le_rfl⟩
    have hvl := abs_lt.mp (hv (l i) (hsub i hl))
    have hvu := abs_lt.mp (hv (u i) (hsub i hu))
    have htol := hεle i
    have hsign :
        (F (l i) < 0 ∧ 0 < F (u i) ∧
          ∀ x ∈ Set.Icc (l i) (u i), 0 < deriv F x) ∨
        (0 < F (l i) ∧ F (u i) < 0 ∧
          ∀ x ∈ Set.Icc (l i) (u i), deriv F x < 0) := by
      rcases hends i with ⟨hp, hfl, hfu⟩ | ⟨hp, hfl, hfu⟩
      · rw [abs_of_neg hfl, abs_of_pos hfu, abs_of_pos hp] at htol
        refine Or.inl ⟨by linarith [htol.1], by linarith [htol.2.1], ?_⟩
        intro x hx
        have hdiff := (abs_lt.mp (hd x (hsub i hx))).1
        have hdf := (abs_lt.mp (hmargin i x hx)).1
        rw [abs_of_pos hp] at hdf
        linarith [htol.2.2]
      · rw [abs_of_pos hfl, abs_of_neg hfu, abs_of_neg hp] at htol
        refine Or.inr ⟨by linarith [htol.1], by linarith [htol.2.1], ?_⟩
        intro x hx
        have hdiff := (abs_lt.mp (hd x (hsub i hx))).2
        have hdf := (abs_lt.mp (hmargin i x hx)).2
        rw [abs_of_neg hp] at hdf
        linarith [htol.2.2]
    exact uniqueSimpleZero_of_endpoint_derivative_signs hlu (hFc.mono (hsub i)) hsign
  choose q hq hqzero hqsimple hqunique using hlocal
  refine ⟨q, ?_, fun i ↦ ⟨hq i, hqzero i, hqsimple i, hqunique i⟩⟩
  intro i j heq
  by_contra hij
  exact (Set.disjoint_left.mp (hdisj i j hij))
    ⟨(hq i).1.le, (hq i).2.le⟩ (heq ▸ ⟨(hq j).1.le, (hq j).2.le⟩)

end Hilbert16
