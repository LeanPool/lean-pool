/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicFixedGridFields
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicAdjacentCoarsening
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicPairRegrouping

/-! # Continuum dyadic one step projectivity -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Double both endpoints of a strict grid interval, as in DOV `L:landscape-S`. -/
def continuumGridDouble (p : ContinuumGridInterval) : ContinuumGridInterval :=
  ⟨(2 * p.val.1, 2 * p.val.2), by have := p.property; omega⟩

private theorem seams_double (p : ContinuumGridInterval) :
    continuumGridSeams (continuumGridDouble p) = 2 * continuumGridSeams p + 1 := by
  -- Cast the positive lengths to integers before doubling.
  have h := continuumGridSeams_add_one p
  have hd := continuumGridSeams_add_one (continuumGridDouble p)
  have hp : 0 ≤ p.val.2 - p.val.1 := by have := p.property; omega
  have ht : ((p.val.2 - p.val.1).toNat : ℤ) = p.val.2 - p.val.1 := Int.toNat_of_nonneg hp
  have htd : (((2 * p.val.2 - 2 * p.val.1).toNat : ℕ) : ℤ) =
      2 * p.val.2 - 2 * p.val.1 := Int.toNat_of_nonneg (by omega)
  change continuumGridSeams (continuumGridDouble p) + 1 =
    (2 * p.val.2 - 2 * p.val.1).toNat at hd
  omega

private theorem path_cast {m n : ℕ} (e : m = n) (x y : ℝ)
    (g : Fin (n + 1) → C(ℝ × ℝ, ℝ)) (z : Fin m → ℝ) :
    continuumFinitePathSum x y (fun t => g (Fin.cast (congrArg (· + 1) e) t)) z =
      continuumFinitePathSum x y g (fun t => z (Fin.cast e.symm t)) := by
  subst n
  rfl

/-- On one fine-product conull event, every coarse field equals its doubled
fine field, by pair regrouping as in DOV `L:landscape-S`. -/
theorem continuumDyadicOneStepProjectivity_ae
    (η ξ : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    [IsProbabilityMeasure (ξ 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp)
    (hcomp_fine : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (hcomp_coarse : ∀ n, ((ξ 0).prod (ξ n)).map comp = ξ (n + 1))
    (hmax_fine : ∀ n, ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (hmax_coarse : ∀ n, ∀ᵐ p ∂(ξ 0).prod (ξ n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (hscale : ξ 0 = η 1) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ => η 0),
      ∀ p : ContinuumGridInterval,
        continuumGridField comp (fun i => comp (ω (2 * i), ω (2 * i + 1))) p =
          continuumGridField comp ω (continuumGridDouble p) := by
  let P := Measure.infinitePi (fun _ : ℤ => η 0)
  let C : (ℤ → C(ℝ × ℝ, ℝ)) → ℤ → C(ℝ × ℝ, ℝ) :=
    fun ω i => comp (ω (2 * i), ω (2 * i + 1))
  have hC : Measurable C := Measurable.of_eval fun i =>
    hc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  -- Adjacent disjoint pairs have the full coarse product law.
  have hlaw : P.map C = Measure.infinitePi (fun _ : ℤ => ξ 0) := by
    apply (continuumDyadicAdjacentCoarsening_jointLaw P (η 0) (ξ 0)
      (fun i ω => ω i) comp (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id))
      (fun i => Measure.infinitePi_map_eval _ i) hc ?_).2
    simpa [hscale] using hcomp_fine 0
  -- Pull the simultaneous coarse block maxima back to the fine product.
  have hcoarse := continuumGridField_attains ξ comp hc hcomp_coarse hmax_coarse
  rw [← hlaw] at hcoarse
  have hcoarse' := ae_of_ae_map hC.aemeasurable hcoarse
  -- Transfer the binary maximum to every adjacent fine pair.
  have hpairs : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ x y : ℝ,
      (∀ z, ω (2*i) (x,z) + ω (2*i+1) (z,y) ≤ C ω i (x,y)) ∧
      ∃ z, ω (2*i) (x,z) + ω (2*i+1) (z,y) = C ω i (x,y) := by
    simp only [ae_all_iff]
    intro i
    -- Independence gives each pair its product law, including negative labels.
    have hi := iIndepFun_infinitePi (P := fun _ : ℤ => η 0) (X := fun _ : ℤ => id) (fun _
      => measurable_id)
    have hpair : P.map (fun ω => (ω (2*i), ω (2*i+1))) = (η 0).prod (η 0) := by
      rw [(hi.indepFun (show 2*i ≠ 2*i+1 by omega)).map_prod_eq_prod_map_map
        (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable,
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hm := hmax_fine 0
    rw [← hpair] at hm
    exact ae_of_ae_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable hm
  have hfine := continuumGridField_attains η comp hc hcomp_fine hmax_fine
  have heq : ∀ᵐ ω ∂P, (fun p => continuumGridField comp (C ω) p) =
      (fun p => continuumGridField comp ω (continuumGridDouble p)) := by
    filter_upwards [hcoarse', hpairs, hfine] with ω hco hp hf
    funext p
    apply ContinuousMap.ext
    intro xy
    rcases xy with ⟨x, y⟩
    -- Identify the doubled edge count and the pair labels.
    let m := continuumGridSeams p
    let n := continuumGridSeams (continuumGridDouble p)
    have hn : 2 * m + 1 = n := (seams_double p).symm
    let f : Fin (2 * m + 2) → C(ℝ × ℝ, ℝ) := fun t =>
      ω (2 * p.val.1 + (t.val : ℤ))
    let g : Fin (m + 1) → C(ℝ × ℝ, ℝ) := fun t => C ω (p.val.1 + (t.val : ℤ))
    have hpair (i : Fin (m + 1)) (a b : ℝ) :
        (∀ s, f ⟨2*i.val, by omega⟩ (a,s) + f ⟨2*i.val+1, by omega⟩ (s,b) ≤ g i (a,b)) ∧
        ∃ s, f ⟨2*i.val, by omega⟩ (a,s) + f ⟨2*i.val+1, by omega⟩ (s,b) = g i (a,b) := by
      simpa [f, g, Nat.cast_add, Nat.cast_mul, mul_add, add_assoc] using hp (p.val.1 + (i.val : ℤ))
        a b
    -- Regroup the coarse maximizer into a fine maximizer and its bound.
    obtain ⟨u, hu, hb⟩ := hco p x y
    obtain ⟨z, hz, hzb⟩ := continuumFinitePathSum_pair_regroup_of_max x y f g
      (continuumGridField comp (C ω) p (x,y)) hpair ⟨hb, ⟨u, hu⟩⟩
    obtain ⟨v, hv, hvb⟩ := hf (continuumGridDouble p) x y
    -- Transport seam tuples across the exact length equality.
    have hcast (z : Fin (2 * m + 1) → ℝ) : continuumFinitePathSum x y f z =
        continuumFinitePathSum x y (fun t : Fin (n+1) =>
          ω ((continuumGridDouble p).val.1 + (t.val : ℤ)))
          (fun t => z (Fin.cast hn.symm t)) := by
      simpa [f, continuumGridDouble] using path_cast hn x y (fun t : Fin (n+1) => ω (2 * p.val.1 +
        (t.val : ℤ))) z
    -- The two attained maxima bound one another.
    have ha := hvb (fun t => z (Fin.cast hn.symm t))
    rw [← hcast z, hz] at ha
    have hb' := hzb (fun t => v (Fin.cast hn t))
    rw [hcast, show (fun t => v (Fin.cast hn (Fin.cast hn.symm t))) = v by funext t; simp,
      hv] at hb'
    exact le_antisymm ha hb'
  filter_upwards [heq] with ω h
  intro p
  exact congrFun h p

/-- Conditional on binary composition and attainment, the one-step coarse
and doubled fine whole-field families have the same law (DOV `L:landscape-S`). -/
theorem continuumDyadicOneStepProjectivity_jointLaw
    (η ξ : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    [IsProbabilityMeasure (ξ 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp)
    (hcomp_fine : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (hcomp_coarse : ∀ n, ((ξ 0).prod (ξ n)).map comp = ξ (n + 1))
    (hmax_fine : ∀ n, ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (hmax_coarse : ∀ n, ∀ᵐ p ∂(ξ 0).prod (ξ n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (hscale : ξ 0 = η 1) :
    (Measure.infinitePi fun _ : ℤ => ξ 0).map (fun ω p => continuumGridField comp ω p) =
      (Measure.infinitePi fun _ : ℤ => η 0).map
        (fun ω p => continuumGridField comp ω (continuumGridDouble p)) := by
  let P := Measure.infinitePi (fun _ : ℤ => η 0)
  let C : (ℤ → C(ℝ × ℝ, ℝ)) → ℤ → C(ℝ × ℝ, ℝ) :=
    fun ω i => comp (ω (2 * i), ω (2 * i + 1))
  have hC : Measurable C := Measurable.of_eval fun i =>
    hc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  -- Adjacent coarsening gives the entire independent coarse product law.
  have hlaw : P.map C = Measure.infinitePi (fun _ : ℤ => ξ 0) := by
    apply (continuumDyadicAdjacentCoarsening_jointLaw P (η 0) (ξ 0)
      (fun i ω => ω i) comp (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id))
      (fun i => Measure.infinitePi_map_eval _ i) hc ?_).2
    simpa [hscale] using hcomp_fine 0
  have heq : ∀ᵐ ω ∂P, (fun p => continuumGridField comp (C ω) p) =
      (fun p => continuumGridField comp ω (continuumGridDouble p)) := by
    filter_upwards [continuumDyadicOneStepProjectivity_ae η ξ comp hc hcomp_fine
      hcomp_coarse hmax_fine hmax_coarse hscale] with ω h
    funext p
    exact h p
  -- Push the common conull family through the measurable field map.
  have hfield := measurable_continuumGridField comp hc
  calc
    _ = P.map (fun ω => continuumGridField comp (C ω)) := by
      rw [← hlaw, Measure.map_map hfield hC]; rfl
    _ = _ := Measure.map_congr heq

end PathLaws.DL
