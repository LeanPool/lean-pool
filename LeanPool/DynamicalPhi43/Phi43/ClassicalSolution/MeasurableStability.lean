/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.ClassicalSolution.MildComparison
import LeanPool.DynamicalPhi43.RegularityStructures.PDE.TorusLift

/-!
# Sup-norm stability of classical solutions

This module supplies the comparison estimate used for the measurability half of item (W5) of
Lemma 4.1 of the statement.  The spatial maximum principle is
applied to the periodic lift on one closed fundamental cube; periodicity also handles a maximum
on a cube face.  The cubic term enters only through
`a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2)`.

The comparison argument is the classical maximum-principle estimate for the classical solutions
of Definition 2.6 of the statement.
-/

public section

open MeasureTheory Set Function Filter
open scoped ContDiff
open scoped Topology

namespace RegularityStructures.Phi43

private theorem upper_comparison_bound
    {W q g : (ℝ × (Fin 3 → ℝ)) → ℝ} {c B T : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B)
    (hWc : ContinuousOn W (Ici 0 ×ˢ Set.univ))
    (hWspace : ∀ {s : ℝ}, 0 < s → ContDiff ℝ 2 (fun y => W (s, y)))
    (hWtime : ∀ {s : ℝ}, 0 < s → ∀ y,
      HasDerivAt (fun r => W (r, y)) (deriv (fun r => W (r, y)) s) s)
    (hperiod : ∀ (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ),
      W (s, Function.update y i (y i + 1)) = W (s, y))
    (hWzero : ∀ y, W (0, y) = 0)
    (hEq : ∀ {s : ℝ}, 0 < s → ∀ y,
      deriv (fun r => W (r, y)) s =
        (∑ i, deriv (deriv (fun r => W (s, Function.update y i r))) (y i)) -
          q (s, y) * W (s, y) + c * W (s, y) + g (s, y))
    (hq : ∀ s y, 0 ≤ q (s, y))
    (hg : ∀ s ∈ Icc 0 T, ∀ y, g (s, y) ≤ B) :
    ∀ s ∈ Icc 0 T, ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1),
      W (s, y) ≤ B * s * Real.exp (|c| * s) := by
  exact finiteWindow_upper_comparison_bound hT hB
    (hWc.mono fun _ hp => ⟨hp.1.1, hp.2⟩)
    (fun hs => hWspace hs.1) (fun hs => hWtime hs.1) hperiod hWzero
    (fun hs => hEq hs.1) hq hg

private theorem contDiff_spatial_slice {u : ℝ × (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Ioi 0 ×ˢ Set.univ)) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 2 (fun y : Fin 3 → ℝ => u (s, y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hAt : ContDiffAt ℝ ∞ u (s, y) :=
    (hu (s, y) ⟨hs, mem_univ y⟩).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
  exact (hAt.comp y (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by norm_num)

private theorem exists_torusProj_mem_cube (x : Torus3) :
    ∃ y ∈ Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1), torusProj y = x := by
  let y : Fin 3 → ℝ := fun i => (AddCircle.equivIoc (1 : ℝ) 0 (x i) : ℝ)
  refine ⟨y, ?_, ?_⟩
  · intro i _
    have hi := (AddCircle.equivIoc (1 : ℝ) 0 (x i)).property
    exact ⟨hi.1.le, by simpa using hi.2⟩
  · funext i
    exact AddCircle.coe_equivIoc

theorem classicalSolution_sup_stability (c : ℝ) {f f' : SpaceTime → ℝ}
    {u₀ : C(Torus3, ℝ)} {u u' : ℝ → C(Torus3, ℝ)}
    (hu : IsClassicalSolution c f u₀ u) (hu' : IsClassicalSolution c f' u₀ u')
    {T : ℝ} (hT : 0 ≤ T) (B : ℝ) (hB : 0 ≤ B)
    (hforce : ∀ s ∈ Icc 0 T, ∀ x : Torus3, |f (s, x) - f' (s, x)| ≤ B) :
    ∀ t ∈ Icc 0 T, ‖u t - u' t‖ ≤ B * t * Real.exp (|c| * t) := by
  by_cases hT0 : T = 0
  · subst T
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [hu.initial, hu'.initial]
    simp
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  let S : Set (ℝ × (Fin 3 → ℝ)) := Ioi 0 ×ˢ Set.univ
  let U : (ℝ × (Fin 3 → ℝ)) → ℝ := fun p => u p.1 (torusProj p.2)
  let V : (ℝ × (Fin 3 → ℝ)) → ℝ := fun p => u' p.1 (torusProj p.2)
  let W : (ℝ × (Fin 3 → ℝ)) → ℝ := fun p => U p - V p
  have hU : ContDiffOn ℝ ∞ U S := by
    simpa [U, S] using hu.contDiffOn
  have hV : ContDiffOn ℝ ∞ V S := by
    simpa [V, S] using hu'.contDiffOn
  have hW : ContDiffOn ℝ ∞ W S := hU.sub hV
  have hperiod : ∀ (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ),
      W (s, Function.update y i (y i + 1)) = W (s, y) := by
    intro s i y
    simp only [W, U, V]
    rw [RegularityStructures.PDE.torusProj_update_add_period]
  have htorus : Continuous torusProj :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hmap : Continuous (fun p : ℝ × (Fin 3 → ℝ) => (p.1, torusProj p.2)) :=
    continuous_fst.prodMk (htorus.comp continuous_snd)
  have hUc : ContinuousOn U (Ici 0 ×ˢ Set.univ) := by
    change ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => u p.1 (torusProj p.2))
      (Ici 0 ×ˢ Set.univ)
    exact hu.continuousOn.comp hmap.continuousOn
      (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hVc : ContinuousOn V (Ici 0 ×ˢ Set.univ) := by
    change ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => u' p.1 (torusProj p.2))
      (Ici 0 ×ˢ Set.univ)
    exact hu'.continuousOn.comp hmap.continuousOn
      (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hWc : ContinuousOn W (Ici 0 ×ˢ Set.univ) := hUc.sub hVc
  have hWzero : ∀ y : Fin 3 → ℝ, W (0, y) = 0 := by
    intro y
    simp [W, U, V, hu.initial, hu'.initial]
  have hUspace {s : ℝ} (hs : 0 < s) := contDiff_spatial_slice hU hs
  have hVspace {s : ℝ} (hs : 0 < s) := contDiff_spatial_slice hV hs
  have hWspace {s : ℝ} (hs : 0 < s) :
      ContDiff ℝ 2 (fun y : Fin 3 → ℝ => W (s, y)) :=
    (hUspace hs).sub (hVspace hs)
  have hsecondW {s : ℝ} (hs : 0 < s) (i : Fin 3) (y : Fin 3 → ℝ) :
      deriv (deriv (fun r => W (s, Function.update y i r))) (y i) =
        deriv (deriv (fun r => U (s, Function.update y i r))) (y i) -
          deriv (deriv (fun r => V (s, Function.update y i r))) (y i) := by
    have hUs := (hUspace hs).comp (contDiff_update 2 y i)
    have hVs := (hVspace hs).comp (contDiff_update 2 y i)
    have hsecond (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [W, hsecond, Function.comp_def] using
      iteratedDeriv_fun_sub (x := y i) hUs.contDiffAt hVs.contDiffAt
  have hWtime {s : ℝ} (hs : 0 < s) (y : Fin 3 → ℝ) :
      HasDerivAt (fun r => W (r, y)) (deriv (fun r => W (r, y)) s) s := by
    have hAt : ContDiffAt ℝ ∞ W (s, y) :=
      (hW (s, y) ⟨hs, mem_univ y⟩).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
    have hpath : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hcomp :=
      (hAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hpath
    have hcomp' := hcomp.congr_deriv hcomp.deriv.symm
    simpa [Function.comp_def] using hcomp'
  let q : (ℝ × (Fin 3 → ℝ)) → ℝ := fun p =>
    U p ^ 2 + U p * V p + V p ^ 2
  have hq : ∀ s y, 0 ≤ q (s, y) := by
    intro s y
    dsimp [q]
    nlinarith [sq_nonneg (U (s, y) + V (s, y)), sq_nonneg (U (s, y)),
      sq_nonneg (V (s, y))]
  have hEq {s : ℝ} (hs : 0 < s) (y : Fin 3 → ℝ) :
      deriv (fun r => W (r, y)) s =
        (∑ i, deriv (deriv (fun r => W (s, Function.update y i r))) (y i)) -
          q (s, y) * W (s, y) + c * W (s, y) +
            (f (s, torusProj y) - f' (s, torusProj y)) := by
    have hAtU : ContDiffAt ℝ ∞ U (s, y) :=
      (hU (s, y) ⟨hs, mem_univ y⟩).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
    have hAtV : ContDiffAt ℝ ∞ V (s, y) :=
      (hV (s, y) ⟨hs, mem_univ y⟩).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
    have hpathU : ContDiffAt ℝ ∞ (fun r => U (r, y)) s :=
      hAtU.comp s (contDiff_id.prodMk contDiff_const).contDiffAt
    have hpathV : ContDiffAt ℝ ∞ (fun r => V (r, y)) s :=
      hAtV.comp s (contDiff_id.prodMk contDiff_const).contDiffAt
    have heqU := hu.equation s hs y
    have heqV := hu'.equation s hs y
    change deriv (fun r => U (r, y)) s =
      (∑ i, deriv (deriv (fun r => U (s, Function.update y i r))) (y i)) -
        U (s, y) ^ 3 + c * U (s, y) + f (s, torusProj y) at heqU
    change deriv (fun r => V (r, y)) s =
      (∑ i, deriv (deriv (fun r => V (s, Function.update y i r))) (y i)) -
        V (s, y) ^ 3 + c * V (s, y) + f' (s, torusProj y) at heqV
    calc
      deriv (fun r => W (r, y)) s =
          deriv (fun r => U (r, y)) s - deriv (fun r => V (r, y)) s := by
        exact deriv_fun_sub (hpathU.differentiableAt (by norm_num))
          (hpathV.differentiableAt (by norm_num))
      _ = ((∑ i, deriv (deriv (fun r => U (s, Function.update y i r))) (y i)) -
          U (s, y) ^ 3 + c * U (s, y) + f (s, torusProj y)) -
          ((∑ i, deriv (deriv (fun r => V (s, Function.update y i r))) (y i)) -
          V (s, y) ^ 3 + c * V (s, y) + f' (s, torusProj y)) := by rw [heqU, heqV]
      _ = (∑ i, deriv (deriv (fun r => W (s, Function.update y i r))) (y i)) -
          q (s, y) * W (s, y) + c * W (s, y) +
            (f (s, torusProj y) - f' (s, torusProj y)) := by
        simp_rw [hsecondW hs]
        simp only [Finset.sum_sub_distrib]
        simp [W, q]
        ring
  let D : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hforce_le : ∀ s ∈ Icc (0 : ℝ) T, ∀ y,
      f (s, torusProj y) - f' (s, torusProj y) ≤ B := by
    intro s hs y
    exact (le_abs_self _).trans (hforce s hs (torusProj y))
  have hupper : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ D,
      W (s, y) ≤ B * s * Real.exp (|c| * s) := by
    exact upper_comparison_bound (q := q)
      (g := fun p => f (p.1, torusProj p.2) - f' (p.1, torusProj p.2))
      hTpos hB hWc hWspace hWtime hperiod hWzero hEq hq
      hforce_le
  let Wn : (ℝ × (Fin 3 → ℝ)) → ℝ := fun p => -W p
  have hWnc : ContinuousOn Wn (Ici 0 ×ˢ Set.univ) := hWc.neg
  have hWnspace {s : ℝ} (hs : 0 < s) :
      ContDiff ℝ 2 (fun y : Fin 3 → ℝ => Wn (s, y)) := by
    simpa [Wn] using (hWspace hs).neg
  have hWntime {s : ℝ} (hs : 0 < s) (y : Fin 3 → ℝ) :
      HasDerivAt (fun r => Wn (r, y)) (deriv (fun r => Wn (r, y)) s) s := by
    have hn := (hWtime hs y).neg
    change HasDerivAt (fun r => -W (r, y))
      (deriv (fun r => -W (r, y)) s) s
    exact hn.congr_deriv hn.deriv.symm
  have hWnperiod : ∀ (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ),
      Wn (s, Function.update y i (y i + 1)) = Wn (s, y) := by
    intro s i y
    simp [Wn, hperiod s i y]
  have hWnzero : ∀ y, Wn (0, y) = 0 := by
    intro y
    simp [Wn, hWzero y]
  have hEqn {s : ℝ} (hs : 0 < s) (y : Fin 3 → ℝ) :
      deriv (fun r => Wn (r, y)) s =
        (∑ i, deriv (deriv (fun r => Wn (s, Function.update y i r))) (y i)) -
          q (s, y) * Wn (s, y) + c * Wn (s, y) +
            (f' (s, torusProj y) - f (s, torusProj y)) := by
    have h := hEq hs y
    have hder := (hWtime hs y).neg.deriv
    have hsecondN : ∀ i,
        deriv (deriv (fun r => Wn (s, Function.update y i r))) (y i) =
          -deriv (deriv (fun r => W (s, Function.update y i r))) (y i) := by
      intro i
      simp [Wn]
    change deriv (fun r => -W (r, y)) s = _
    have hder' : deriv (fun r => -W (r, y)) s = -deriv (fun r => W (r, y)) s := by
      rw [show (fun r => -W (r, y)) = -(fun r => W (r, y)) by
        funext r; rfl]
      exact hder
    rw [hder']
    simp_rw [hsecondN]
    simp [Wn]
    ring_nf at h ⊢
    linarith
  have hforce_neg : ∀ s ∈ Icc (0 : ℝ) T, ∀ y,
      f' (s, torusProj y) - f (s, torusProj y) ≤ B := by
    intro s hs y
    have hf := hforce s hs (torusProj y)
    rw [abs_sub_comm] at hf
    exact (le_abs_self _).trans hf
  have hupperN : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ D,
      Wn (s, y) ≤ B * s * Real.exp (|c| * s) := by
    exact upper_comparison_bound (q := q)
      (g := fun p => f' (p.1, torusProj p.2) - f (p.1, torusProj p.2))
      hTpos hB hWnc hWnspace hWntime hWnperiod hWnzero hEqn hq
      hforce_neg
  intro t ht
  have hbound0 : 0 ≤ B * t * Real.exp (|c| * t) :=
    mul_nonneg (mul_nonneg hB ht.1) (Real.exp_nonneg _)
  apply (ContinuousMap.norm_le (u t - u' t) hbound0).2
  intro x
  obtain ⟨y, hy, hproj⟩ := exists_torusProj_mem_cube x
  have hup := hupper t ht y hy
  have hlow := hupperN t ht y hy
  have habs : |W (t, y)| ≤ B * t * Real.exp (|c| * t) := by
    apply abs_le.2
    constructor
    · linarith [hlow]
    · exact hup
  simpa [W, U, V, hproj, Real.norm_eq_abs] using habs

end RegularityStructures.Phi43

end
