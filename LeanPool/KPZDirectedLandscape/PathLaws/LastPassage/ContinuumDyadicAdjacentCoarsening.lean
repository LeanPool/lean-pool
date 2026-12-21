/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicBlockRegrouping
public import Mathlib.Probability.Independence.InfinitePi

/-! # Continuum dyadic adjacent coarsening -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The composed adjacent field has the prescribed marginal law. The output
law is supplied by DOV Proposition `P:geod-eqn`, lines 2229–2238, to this
auxiliary step with a measurable composer. -/
theorem continuumDyadicAdjacentCoarsening_marginal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν μ : Measure C(ℝ × ℝ, ℝ)) (F : ℤ → Ω → C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hlaw : ∀ i, P.map (F i) = ν) (hcomp : Measurable comp)
    (hcomposition : (ν.prod ν).map comp = μ) (i : ℤ) :
    P.map (fun ω => comp (F (2 * i) ω, F (2 * i + 1) ω)) = μ := by
  -- The two adjacent fine fields are independent and have the prescribed laws.
  have hpair : P.map (fun ω => (F (2 * i) ω, F (2 * i + 1) ω)) = ν.prod ν := by
    rw [(hind.indepFun (show 2 * i ≠ 2 * i + 1 by omega)).map_prod_eq_prod_map_map
      (hF _).aemeasurable (hF _).aemeasurable, hlaw, hlaw]
  -- Push the pair law through the measurable composer.
  change P.map (comp ∘ fun ω => (F (2 * i) ω, F (2 * i + 1) ω)) = μ
  rw [← Measure.map_map hcomp ((hF (2 * i)).prodMk (hF (2 * i + 1))),
    hpair, hcomposition]

/-- Distinct composed adjacent pairs are pairwise independent. This Lean
deduction uses `iIndepFun.indepFun_prodMk_prodMk` and fills the omitted
disjoint-pair argument at DOV `L:landscape-S`, line 2677. -/
theorem continuumDyadicAdjacentCoarsening_pairwise_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℤ → Ω → C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hcomp : Measurable comp) {i j : ℤ} (hij : i ≠ j) :
    IndepFun (fun ω => comp (F (2 * i) ω, F (2 * i + 1) ω))
      (fun ω => comp (F (2 * j) ω, F (2 * j + 1) ω)) P := by
  -- Distinct integer blocks contain no common fine index.
  have hblocks := hind.indepFun_prodMk_prodMk hF (2 * i) (2 * i + 1)
    (2 * j) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)
  -- Apply the same measurable composer to each independent block.
  exact hblocks.comp hcomp hcomp

/-- Given the output law supplied by DOV Proposition `P:geod-eqn`, lines
2229–2238, and a measurable composer, the disjoint-pair and countable
product-law deductions here fill the omitted argument at DOV
`L:landscape-S`, line 2677. -/
theorem continuumDyadicAdjacentCoarsening_jointLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν μ : Measure C(ℝ × ℝ, ℝ)) (F : ℤ → Ω → C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hlaw : ∀ i, P.map (F i) = ν) (hcomp : Measurable comp)
    (hcomposition : (ν.prod ν).map comp = μ) :
    iIndepFun (fun i ω => comp (F (2 * i) ω, F (2 * i + 1) ω)) P ∧
    P.map (fun ω i => comp (F (2 * i) ω, F (2 * i + 1) ω)) =
      Measure.infinitePi (fun _ : ℤ => μ) := by
  -- The common marginal is a probability law, since it is a measurable image of P.
  let : IsProbabilityMeasure ν := by
    rw [← hlaw 0]
    exact (Measure.isProbabilityMeasure_map_iff (hF 0).aemeasurable).2 inferInstance
  let G : ℤ → Fin 2 → Ω → C(ℝ × ℝ, ℝ) :=
    fun i j => F (2 * i + j.val)
  -- The integer pairs index disjoint fine fields, including at negative indices.
  have hinj : Function.Injective (fun p : ℤ × Fin 2 => 2 * p.1 + (p.2.val : ℤ)) := by
    intro ⟨i, j⟩ ⟨k, l⟩ h
    dsimp only at h
    have hj := j.isLt
    have hl := l.isLt
    have hik : i = k := by omega
    have hjl : j = l := by apply Fin.ext; omega
    subst hik
    subst hjl
    rfl
  have hflatind : iIndepFun (fun p : ℤ × Fin 2 => G p.1 p.2) P :=
    hind.precomp hinj
  let U : Ω → ((ℤ × Fin 2) → C(ℝ × ℝ, ℝ)) := fun ω p => G p.1 p.2 ω
  let E := MeasurableEquiv.curry ℤ (Fin 2) C(ℝ × ℝ, ℝ)
  have hU : Measurable U := measurable_pi_iff.mpr fun p => hF _
  -- Identify the flattened law and curry its product measure into block laws.
  have hflat : P.map U = Measure.infinitePi (fun _ : ℤ × Fin 2 => ν) := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (P := P) (X := fun p : ℤ × Fin 2 => G p.1 p.2) (fun p => hF _)).mp hflatind
    simpa only [U, G, hlaw] using h
  have hcurried : E ∘ U = fun ω i j => G i j ω := by funext ω i j; rfl
  have hjoint : P.map (fun ω i j => G i j ω) =
      Measure.infinitePi (fun _ : ℤ => Measure.infinitePi (fun _ : Fin 2 => ν)) := by
    calc
      _ = (P.map U).map E := by rw [← hcurried, Measure.map_map E.measurable hU]
      _ = (Measure.infinitePi (fun _ : ℤ × Fin 2 => ν)).map E := congrArg (Measure.map E) hflat
      _ = _ := Measure.infinitePi_map_curry (fun (_ : ℤ) (_ : Fin 2) => ν)
  -- Each block has the corresponding two-coordinate product law.
  have hblock (i : ℤ) : P.map (fun ω j => G i j ω) =
      Measure.infinitePi (fun _ : Fin 2 => ν) := by
    have hinji : Function.Injective (fun j : Fin 2 => 2 * i + (j.val : ℤ)) := by
      intro j k h
      dsimp only at h
      apply Fin.ext
      omega
    have hi := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (P := P) (X := G i) (fun j => hF _)).mp (hind.precomp hinji)
    simpa only [G, hlaw] using hi
  -- The whole block law and its marginals imply mutual block independence.
  have hblocks : iIndepFun (fun i ω j => G i j ω) P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i => measurable_pi_iff.mpr (fun j => hF _))).mpr
    change P.map (fun ω i j => G i j ω) =
      Measure.infinitePi (fun i => P.map (fun ω j => G i j ω))
    simp_rw [hblock]
    exact hjoint
  -- Compose each block measurably, then substitute the established marginal law.
  have hc : Measurable (fun v : Fin 2 → C(ℝ × ℝ, ℝ) => comp (v 0, v 1)) :=
    hcomp.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hcoarse : iIndepFun (fun i ω => comp (F (2 * i) ω, F (2 * i + 1) ω)) P := by
    simpa only [G, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
      Function.comp_def, Fin.isValue, Nat.cast_ofNat] using hblocks.comp (fun _ v => comp (v 0,
        v 1)) (fun _ => hc)
  refine ⟨hcoarse, ?_⟩
  have hm : ∀ i : ℤ, Measurable (fun ω => comp (F (2 * i) ω, F (2 * i + 1) ω)) :=
    fun i => hcomp.comp ((hF _).prodMk (hF _))
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hcoarse
  simpa only [continuumDyadicAdjacentCoarsening_marginal P ν μ F comp hF hind hlaw hcomp
    hcomposition] using h

end PathLaws.DL
