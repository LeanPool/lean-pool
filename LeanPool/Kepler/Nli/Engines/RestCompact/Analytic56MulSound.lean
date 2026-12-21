/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56SoundBase

/-!
# Analytic56Mul Sound

Kepler.Nli.Engines.RestCompact.Analytic56MulSound — Sparse Multiplier Soundness for
`Analytic56Core`.

Proves `AEncl` soundness for all 4 face-triple `mulAJ3_*`, all 12 non-opposite 2-var `mulAJ2_*`,
all 6 single-var `mulAJ1_*`, `mulAJ1_dispatch_encl`, and `mulByYk_encl`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound


private theorem fin6_m (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i
  <;> simp

private theorem g1_zero {f g : (Fin 6 → ℝ) → ℝ} {b : CBox6} {i : Fin 6} {ga bv : SI}
    (df : ContDiffAt ℝ 2 f (boxMidV2 b)) (dg : ContDiffAt ℝ 2 g (boxMidV2 b))
    (hd : partial1 i g (boxMidV2 b) = 0)
    (hga : siMem ga (partial1 i f (boxMidV2 b))) (hbv : siMem bv (g (boxMidV2 b))) :
    siMem (siMul56K ga bv) (partial1 i (fun x => f x * g x) (boxMidV2 b)) := by
  rw [partial1_mul (df.of_le (by norm_num)) (dg.of_le (by norm_num)) i, hd, mul_zero, zero_add,
    mul_comm]
  exact siMem_mul56K hga hbv

private theorem g1_act {f g : (Fin 6 → ℝ) → ℝ} {b : CBox6} {i : Fin 6} {ga gb v bv : SI}
    (df : ContDiffAt ℝ 2 f (boxMidV2 b)) (dg : ContDiffAt ℝ 2 g (boxMidV2 b))
    (hgb : siMem gb (partial1 i g (boxMidV2 b))) (hv : siMem v (f (boxMidV2 b)))
    (hga : siMem ga (partial1 i f (boxMidV2 b))) (hbv : siMem bv (g (boxMidV2 b))) :
    siMem (siAddK (siMul56K gb v) (siMul56K ga bv)) (partial1 i (fun x => f x * g x) (boxMidV2 b))
      := by
  rw [partial1_mul (df.of_le (by norm_num)) (dg.of_le (by norm_num)) i, mul_comm (f _), mul_comm (g
    _)]
  exact siMem_addK (siMem_mul56K hgb hv) (siMem_mul56K hga hbv)

private theorem e2_00 {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i j : Fin 6} {ea vb : SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hi : partial1 i g ξ = 0) (hj : partial1 j g ξ = 0) (hij : partial2 j i g ξ = 0)
    (hea : siMem ea (partial2 j i f ξ)) (hvb : siMem vb (g ξ)) :
    siMem (siMul56K ea vb) (partial2 j i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg j i, hi, hj, hij, mul_zero, zero_mul, add_zero, zero_add, mul_zero,
    add_zero, mul_comm]
  exact siMem_mul56K hea hvb

private theorem e2_01 {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i j : Fin 6} {ea vb pi pj : SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hi : partial1 i g ξ = 0) (hij : partial2 j i g ξ = 0)
    (hea : siMem ea (partial2 j i f ξ)) (hvb : siMem vb (g ξ))
    (hpi : siMem pi (partial1 i f ξ)) (hpj : siMem pj (partial1 j g ξ)) :
    siMem (siAddK (siMul56K ea vb) (siMul56K pi pj)) (partial2 j i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg j i, hi, hij, mul_zero, zero_mul, add_zero, zero_add, mul_comm (g ξ)]
  exact siMem_addK (siMem_mul56K hea hvb) (siMem_mul56K hpi hpj)

private theorem e2_10 {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i j : Fin 6} {ea vb pi pj : SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hj : partial1 j g ξ = 0) (hij : partial2 j i g ξ = 0)
    (hea : siMem ea (partial2 j i f ξ)) (hvb : siMem vb (g ξ))
    (hpi : siMem pi (partial1 i g ξ)) (hpj : siMem pj (partial1 j f ξ)) :
    siMem (siAddK (siMul56K ea vb) (siMul56K pi pj)) (partial2 j i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg j i, hj, hij, mul_zero, zero_add, mul_zero, add_zero, add_comm, mul_comm (g
    ξ)]
  exact siMem_addK (siMem_mul56K hea hvb) (siMem_mul56K hpi hpj)

private theorem e2_11_off {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i j : Fin 6} {ea vb eb va pi pj
  qi qj : SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hea : siMem ea (partial2 j i f ξ)) (hvb : siMem vb (g ξ))
    (heb : siMem eb (partial2 j i g ξ)) (hva : siMem va (f ξ))
    (hpi : siMem pi (partial1 i g ξ)) (hqj : siMem qj (partial1 j f ξ))
    (hqi : siMem qi (partial1 i f ξ)) (hpj : siMem pj (partial1 j g ξ)) :
    siMem (siAddK (siAddK (siMul56K ea vb) (siMul56K eb va)) (siAddK (siMul56K pi qj) (siMul56K qi
      pj)))
      (partial2 j i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg j i]
  have h := siMem_addK (siMem_addK (siMem_mul56K hea hvb) (siMem_mul56K heb hva))
    (siMem_addK (siMem_mul56K hpi hqj) (siMem_mul56K hqi hpj))
  have heq : ((partial2 j i f ξ * g ξ + partial2 j i g ξ * f ξ) +
      (partial1 i g ξ * partial1 j f ξ + partial1 i f ξ * partial1 j g ξ)) =
      (f ξ * partial2 j i g ξ + partial1 i g ξ * partial1 j f ξ) +
      (g ξ * partial2 j i f ξ + partial1 i f ξ * partial1 j g ξ) := by
    ring
  exact heq ▸ h

private theorem e2_11_diag {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i : Fin 6} {ea vb eb va pi qi :
  SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hea : siMem ea (partial2 i i f ξ)) (hvb : siMem vb (g ξ))
    (heb : siMem eb (partial2 i i g ξ)) (hva : siMem va (f ξ))
    (hpi : siMem pi (partial1 i g ξ)) (hqi : siMem qi (partial1 i f ξ)) :
    siMem (siAddK (siAddK (siMul56K ea vb) (siMul56K eb va)) (siDblK (siMul56K pi qi)))
      (partial2 i i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg i i]
  have h := siMem_addK (siMem_addK (siMem_mul56K hea hvb) (siMem_mul56K heb hva))
    (siMem_dblK (siMem_mul56K hpi hqi))
  have heq : ((partial2 i i f ξ * g ξ + partial2 i i g ξ * f ξ) +
      (partial1 i g ξ * partial1 i f ξ + partial1 i g ξ * partial1 i f ξ)) =
      (f ξ * partial2 i i g ξ + partial1 i g ξ * partial1 i f ξ) +
      (g ξ * partial2 i i f ξ + partial1 i f ξ * partial1 i g ξ) := by
    ring
  exact heq ▸ h

private theorem e2_10_rev {f g : (Fin 6 → ℝ) → ℝ} {ξ : Fin 6 → ℝ} {i j : Fin 6} {ea vb pi pj : SI}
    (df : ContDiffAt ℝ 2 f ξ) (dg : ContDiffAt ℝ 2 g ξ)
    (hj : partial1 j g ξ = 0) (hij : partial2 j i g ξ = 0)
    (hea : siMem ea (partial2 j i f ξ)) (hvb : siMem vb (g ξ))
    (hpi : siMem pi (partial1 i g ξ)) (hpj : siMem pj (partial1 j f ξ)) :
    siMem (siAddK (siMul56K ea vb) (siMul56K pj pi)) (partial2 j i (fun x => f x * g x) ξ) := by
  rw [partial2_mul df dg j i, hj, hij, mul_zero, zero_add, mul_zero, add_zero, add_comm,
      mul_comm (g ξ), mul_comm (partial1 i g ξ) (partial1 j f ξ)]
  exact siMem_addK (siMem_mul56K hea hvb) (siMem_mul56K hpj hpi)


theorem mulAJ3_015_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ} {B : J3}
    (hA : AEncl b f A) (hB : J3Encl b 0 1 5 g B)
    {VA VB pa pb pc : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hpa : ∀ x, boxMemV2 b x → siMem pa (partial1 0 g x))
    (hpb : ∀ x, boxMemV2 b x → siMem pb (partial1 1 g x))
    (hpc : ∀ x, boxMemV2 b x → siMem pc (partial1 5 g x)) :
    AEncl b (fun x => f x * g x) (mulAJ3_015 A VA PA B VB pa pb pc) := by
  have hm := hA.mid_mem
  unfold mulAJ3_015; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)) (siMem_mul56K
    hA.v_mem hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.ga_mem hA.v_mem (hA.g_mem 0) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gb_mem hA.v_mem (hA.g_mem 1) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 2 (by decide) (by decide) (by decide))
      (hA.g_mem 2) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 3 (by decide) (by decide) (by decide))
      (hA.g_mem 3) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 4 (by decide) (by decide) (by decide))
      (hA.g_mem 4) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gc_mem hA.v_mem (hA.g_mem 5) hB.v_mem)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hVB ξ hξ)
      (hB.haa_mem ξ hξ) (hVA ξ hξ) (hpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 1 0 ξ hξ) (hVB ξ hξ)
      (hB.hba_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 1) (hpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hVB ξ hξ)
      (hB.hbb_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 2) (hpa ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 2) (hpb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 2 2 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 2 2 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 3) (hpa ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 3) (hpb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 3 2 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 3 3 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 4) (hpa ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 4) (hpb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 4 2 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 4 3 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 4 4 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 4 4 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 0 ξ hξ) (hVB ξ hξ)
      (hB.hca_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 5) (hpa ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 1 ξ hξ) (hVB ξ hξ)
      (hB.hcb_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 5) (hpb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 2 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 3 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 4 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hVB ξ hξ)
      (hB.hcc_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 5))

theorem mulAJ3_024_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ} {B : J3}
    (hA : AEncl b f A) (hB : J3Encl b 0 2 4 g B)
    {VA VB pa pb pc : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hpa : ∀ x, boxMemV2 b x → siMem pa (partial1 0 g x))
    (hpb : ∀ x, boxMemV2 b x → siMem pb (partial1 2 g x))
    (hpc : ∀ x, boxMemV2 b x → siMem pc (partial1 4 g x)) :
    AEncl b (fun x => f x * g x) (mulAJ3_024 A VA PA B VB pa pb pc) := by
  have hm := hA.mid_mem
  unfold mulAJ3_024; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)) (siMem_mul56K
    hA.v_mem hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.ga_mem hA.v_mem (hA.g_mem 0) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 1 (by decide) (by decide) (by decide))
      (hA.g_mem 1) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gb_mem hA.v_mem (hA.g_mem 2) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 3 (by decide) (by decide) (by decide))
      (hA.g_mem 3) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gc_mem hA.v_mem (hA.g_mem 4) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 5 (by decide) (by decide) (by decide))
      (hA.g_mem 5) hB.v_mem)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hVB ξ hξ)
      (hB.haa_mem ξ hξ) (hVA ξ hξ) (hpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 1) (hpa ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 1 1 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 1 1 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 2 0 ξ hξ) (hVB ξ hξ)
      (hB.hba_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 2) (hpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 2 1 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ)
      (hVB ξ hξ) (hpb ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hVB ξ hξ)
      (hB.hbb_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 3) (hpa ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 3 1 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 3) (hpb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 3 3 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 4 0 ξ hξ) (hVB ξ hξ)
      (hB.hca_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 4) (hpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 1 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 4 2 ξ hξ) (hVB ξ hξ)
      (hB.hcb_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 2) (hPA ξ hξ 4) (hpb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 3 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hVB ξ hξ)
      (hB.hcc_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpa ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 1 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 3 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 3 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpc ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 5 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 5 ξ hξ) (hVB ξ hξ))

theorem mulAJ3_123_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ} {B : J3}
    (hA : AEncl b f A) (hB : J3Encl b 1 2 3 g B)
    {VA VB pa pb pc : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hpa : ∀ x, boxMemV2 b x → siMem pa (partial1 1 g x))
    (hpb : ∀ x, boxMemV2 b x → siMem pb (partial1 2 g x))
    (hpc : ∀ x, boxMemV2 b x → siMem pc (partial1 3 g x)) :
    AEncl b (fun x => f x * g x) (mulAJ3_123 A VA PA B VB pa pb pc) := by
  have hm := hA.mid_mem
  unfold mulAJ3_123; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)) (siMem_mul56K
    hA.v_mem hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 0 (by decide) (by decide) (by decide))
      (hA.g_mem 0) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.ga_mem hA.v_mem (hA.g_mem 1) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gb_mem hA.v_mem (hA.g_mem 2) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gc_mem hA.v_mem (hA.g_mem 3) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 4 (by decide) (by decide) (by decide))
      (hA.g_mem 4) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 5 (by decide) (by decide) (by decide))
      (hA.g_mem 5) hB.v_mem)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 0 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 0 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 1 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ)
      (hVB ξ hξ) (hpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hVB ξ hξ)
      (hB.haa_mem ξ hξ) (hVA ξ hξ) (hpa ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 2 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ)
      (hVB ξ hξ) (hpb ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 2 1 ξ hξ) (hVB ξ hξ)
      (hB.hba_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 2) (hpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hVB ξ hξ)
      (hB.hbb_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 3 1 ξ hξ) (hVB ξ hξ)
      (hB.hca_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 3) (hpa ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 3 2 ξ hξ) (hVB ξ hξ)
      (hB.hcb_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 2) (hPA ξ hξ 3) (hpb ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ)
      (hB.hcc_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 4 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 4) (hpa ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 4) (hpb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 4) (hpc ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 4 4 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 4 4 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpa ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ)
      (hVB ξ hξ) (hPA ξ hξ 5) (hpc ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 4 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 4 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 5 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 5 5 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 5 5 ξ hξ) (hVB ξ hξ))

theorem mulAJ3_345_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ} {B : J3}
    (hA : AEncl b f A) (hB : J3Encl b 3 4 5 g B)
    {VA VB pa pb pc : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hpa : ∀ x, boxMemV2 b x → siMem pa (partial1 3 g x))
    (hpb : ∀ x, boxMemV2 b x → siMem pb (partial1 4 g x))
    (hpc : ∀ x, boxMemV2 b x → siMem pc (partial1 5 g x)) :
    AEncl b (fun x => f x * g x) (mulAJ3_345 A VA PA B VB pa pb pc) := by
  have hm := hA.mid_mem
  unfold mulAJ3_345; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)) (siMem_mul56K
    hA.v_mem hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 0 (by decide) (by decide) (by decide))
      (hA.g_mem 0) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 1 (by decide) (by decide) (by decide))
      (hA.g_mem 1) hB.v_mem)
    (g1_zero (hA.diff2 _ hm) (hB.diff2 _ hm) (hB.dep3 _ hm 2 (by decide) (by decide) (by decide))
      (hA.g_mem 2) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.ga_mem hA.v_mem (hA.g_mem 3) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gb_mem hA.v_mem (hA.g_mem 4) hB.v_mem)
    (g1_act (hA.diff2 _ hm) (hB.diff2 _ hm) hB.gc_mem hA.v_mem (hA.g_mem 5) hB.v_mem)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 0 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 0 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 1 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 1 1 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 1 1 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 2 0 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 2 1 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by decide)) (hB.dep3_2 ξ hξ 2 2 (Or.inl ⟨by
      decide, by decide, by decide⟩)) (hA.e_mem 2 2 ξ hξ) (hVB ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ)
      (hVB ξ hξ) (hpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 1 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ)
      (hVB ξ hξ) (hpa ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 3 2 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ)
      (hVB ξ hξ) (hpa ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ)
      (hB.haa_mem ξ hξ) (hVA ξ hξ) (hpa ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ)
      (hVB ξ hξ) (hpb ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 1 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ)
      (hVB ξ hξ) (hpb ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 4 2 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ)
      (hVB ξ hξ) (hpb ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 4 3 ξ hξ) (hVB ξ hξ)
      (hB.hba_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 3) (hPA ξ hξ 4) (hpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hVB ξ hξ)
      (hB.hbb_mem ξ hξ) (hVA ξ hξ) (hpb ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 0 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 0 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 1 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 1 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hB.dep3 ξ hξ 2 (by decide) (by decide) (by
      decide)) (hB.dep3_2 ξ hξ 5 2 (Or.inr ⟨by decide, by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ)
      (hVB ξ hξ) (hpc ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 3 ξ hξ) (hVB ξ hξ)
      (hB.hca_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 3) (hPA ξ hξ 5) (hpa ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 4 ξ hξ) (hVB ξ hξ)
      (hB.hcb_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 4) (hPA ξ hξ 5) (hpb ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hVB ξ hξ)
      (hB.hcc_mem ξ hξ) (hVA ξ hξ) (hpc ξ hξ) (hPA ξ hξ 5))

theorem mulAJ2_01_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 0 → k ≠ 1 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 0 ∧ i ≠ 1) ∨ (j ≠ 0 ∧ j ≠ 1) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 0 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 1 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 0 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 1 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 0 0 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 0 1 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 1 1 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_01 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_01; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 0) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 1) (hbpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_02_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 0 → k ≠ 2 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 0 ∧ i ≠ 2) ∨ (j ≠ 0 ∧ j ≠ 2) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 0 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 2 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 0 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 2 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 0 0 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 0 2 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 2 2 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_02 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_02; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 1) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 2) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_04_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 0 → k ≠ 4 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 0 ∧ i ≠ 4) ∨ (j ≠ 0 ∧ j ≠ 4) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 0 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 4 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 0 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 4 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 0 0 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 0 4 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 4 4 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_04 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_04; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 1) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 4) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_05_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 0 → k ≠ 5 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 0 ∧ i ≠ 5) ∨ (j ≠ 0 ∧ j ≠ 5) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 0 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 5 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 0 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 5 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 0 0 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 0 5 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 5 5 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_05 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_05; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 0))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 1) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 0) (hPA ξ hξ 5) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      4))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 5))

theorem mulAJ2_12_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 1 → k ≠ 2 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 1 ∧ i ≠ 2) ∨ (j ≠ 1 ∧ j ≠ 2) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 1 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 2 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 1 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 2 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 1 1 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 1 2 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 2 2 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_12 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_12; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 1) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 2) (hbpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_13_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 1 → k ≠ 3 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 1 ∧ i ≠ 3) ∨ (j ≠ 1 ∧ j ≠ 3) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 1 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 3 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 1 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 3 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 1 1 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 1 3 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 3 3 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_13 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_13; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 3) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_15_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 1 → k ≠ 5 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 1 ∧ i ≠ 5) ∨ (j ≠ 1 ∧ j ≠ 5) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 1 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 5 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 1 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 5 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 1 1 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 1 5 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 5 5 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_15 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_15; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 1 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 1))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 1) (hPA ξ hξ 5) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      4))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 5))

theorem mulAJ2_23_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 2 → k ≠ 3 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 2 ∧ i ≠ 3) ∨ (j ≠ 2 ∧ j ≠ 3) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 2 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 3 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 2 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 3 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 2 2 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 2 3 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 3 3 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_23 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_23; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 2) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 2) (hPA ξ hξ 3) (hbpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_24_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 2 → k ≠ 4 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 2 ∧ i ≠ 4) ∨ (j ≠ 2 ∧ j ≠ 4) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 2 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 4 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 2 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 4 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 2 2 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 2 4 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 4 4 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_24 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_24; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 2 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 2 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 2))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 2) (hPA ξ hξ 4) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_34_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 3 → k ≠ 4 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 3 ∧ i ≠ 4) ∨ (j ≠ 3 ∧ j ≠ 4) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 3 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 4 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 3 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 4 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 3 3 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 3 4 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 4 4 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_34 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_34; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 3) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 5 (by decide) (by decide)) (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 3) (hPA ξ hξ 4) (hbpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 5 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 5 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 5 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (hbpb ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 5 (by decide) (by decide)) (hdep1 ξ
      hξ 5 (by decide) (by decide)) (hdep2 ξ hξ 5 5 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 5 5 ξ
      hξ) (hbvb ξ hξ))

theorem mulAJ2_35_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 3 → k ≠ 5 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 3 ∧ i ≠ 5) ∨ (j ≠ 3 ∧ j ≠ 5) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 3 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 5 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 3 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 5 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 3 3 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 3 5 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 5 5 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_35 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_35; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 4 (by decide) (by decide)) (hA.g_mem 4) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 3 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 3 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 3 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 3))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 4 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 4 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 4 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (hbpa ξ
      hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep1 ξ
      hξ 4 (by decide) (by decide)) (hdep2 ξ hξ 4 4 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 4 4 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 3) (hPA ξ hξ 5) (hbpa ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 4 (by decide) (by decide)) (hdep2 ξ
      hξ 5 4 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      4))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 5))

theorem mulAJ2_45_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (hgC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x)
    (hdep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ 4 → k ≠ 5 → partial1 k g x = 0)
    (hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ 4 ∧ i ≠ 5) ∨ (j ≠ 4 ∧ j ≠ 5) → partial2 j i g x = 0)
    {VA bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (g (boxMidV2 b))) (hbga : siMem bga (partial1 4 g (boxMidV2 b))) (hbgb : siMem
      bgb (partial1 5 g (boxMidV2 b)))
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (g x))
    (hbpa : ∀ x, boxMemV2 b x → siMem bpa (partial1 4 g x)) (hbpb : ∀ x, boxMemV2 b x → siMem bpb
      (partial1 5 g x))
    (hbhaa : ∀ ξ, boxMemV2 b ξ → siMem bhaa (partial2 4 4 g ξ))
    (hbhba : ∀ ξ, boxMemV2 b ξ → siMem bhba (partial2 4 5 g ξ))
    (hbhbb : ∀ ξ, boxMemV2 b ξ → siMem bhbb (partial2 5 5 g ξ)) :
    AEncl b (fun x => f x * g x) (mulAJ2_45 A VA PA bv bga bgb bvb bpa bpb bhaa bhba bhbb) := by
  have hm := hA.mid_mem
  unfold mulAJ2_45; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul (hgC2 x hx)) (siMem_mul56K hA.v_mem
    hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 0 (by decide) (by decide)) (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 1 (by decide) (by decide)) (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 2 (by decide) (by decide)) (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) (hgC2 _ hm) (hdep1 _ hm 3 (by decide) (by decide)) (hA.g_mem 3) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbga hA.v_mem (hA.g_mem 4) hbv)
    (g1_act (hA.diff2 _ hm) (hgC2 _ hm) hbgb hA.v_mem (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 0 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 0 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 1 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 1 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 1 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 2 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 2 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 2 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 2 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 0 (by decide) (by decide)) (hdep2 ξ hξ 3 0 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 0 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 1 (by decide) (by decide)) (hdep2 ξ hξ 3 1 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 1 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 2 (by decide) (by decide)) (hdep2 ξ hξ 3 2 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 2 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep1 ξ
      hξ 3 (by decide) (by decide)) (hdep2 ξ hξ 3 3 (Or.inl ⟨by decide, by decide⟩)) (hA.e_mem 3 3 ξ
      hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 4 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 4 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 4 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 4 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hbpa ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ) (hbhaa ξ hξ)
      (hVA ξ hξ) (hbpa ξ hξ) (hPA ξ hξ 4))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 0 (by decide) (by decide)) (hdep2 ξ
      hξ 5 0 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 1 (by decide) (by decide)) (hdep2 ξ
      hξ 5 1 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 2 (by decide) (by decide)) (hdep2 ξ
      hξ 5 2 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hdep1 ξ hξ 3 (by decide) (by decide)) (hdep2 ξ
      hξ 5 3 (Or.inr ⟨by decide, by decide⟩)) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hbpb ξ hξ) (hPA ξ hξ
      3))
    (fun ξ hξ => e2_11_off (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hbhba ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 4) (hPA ξ hξ 5) (hbpa ξ hξ))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) (hgC2 ξ hξ) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ) (hbhbb ξ hξ)
      (hVA ξ hξ) (hbpb ξ hξ) (hPA ξ hξ 5))

theorem mulAJ1_0_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 0)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 0)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 0)) (mulAJ1_0 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 0) := by
    have := contDiff_coord6 0
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 0) x = if m = 0 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 0).const_mul c1)).congr_deriv ?_
    by_cases h : m = 0 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 0) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 0 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_0; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 0) hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 1)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 2)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 3)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 4)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 5)
      hbv)
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 0))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 1) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 1) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 2) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 3) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 4) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 5) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ))

theorem mulAJ1_1_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 1)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 1)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 1)) (mulAJ1_1 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 1) := by
    have := contDiff_coord6 1
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 1) x = if m = 1 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 1).const_mul c1)).congr_deriv ?_
    by_cases h : m = 1 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 1) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 1 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_1; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 0)
      hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 1) hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 2)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 3)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 4)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 5)
      hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 0 0) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 0))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 1))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 2) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 2) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 3) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 4) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 5) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ))

theorem mulAJ1_2_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 2)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 2)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 2)) (mulAJ1_2 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 2) := by
    have := contDiff_coord6 2
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 2) x = if m = 2 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 2).const_mul c1)).congr_deriv ?_
    by_cases h : m = 2 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 2) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 2 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_2; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 0)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 1)
      hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 2) hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 3)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 4)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 5)
      hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 0 0) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 1) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 1))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 2))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 3) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 3) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 4) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 5) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ))

theorem mulAJ1_3_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 3)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 3)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 3)) (mulAJ1_3 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 3) := by
    have := contDiff_coord6 3
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 3) x = if m = 3 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 3).const_mul c1)).congr_deriv ?_
    by_cases h : m = 3 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 3) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 3 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_3; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 0)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 1)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 2)
      hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 3) hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 4)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 5)
      hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 0 0) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 1) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 2) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 2))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 3))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 4) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 4) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 5) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ))

theorem mulAJ1_4_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 4)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 4)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 4)) (mulAJ1_4 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 4) := by
    have := contDiff_coord6 4
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 4) x = if m = 4 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 4).const_mul c1)).congr_deriv ?_
    by_cases h : m = 4 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 4) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 4 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_4; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 0)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 1)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 2)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 3)
      hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 4) hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 5)
      hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 0 0) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 1) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 2) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 3) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 3))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 4))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_01 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (hPA ξ hξ 5) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 5 5) (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ))

theorem mulAJ1_5_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ)
    {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b 5)) (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x 5)) (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x 5)) (mulAJ1_5 A VA PA bv bg bvb bp bh) := by
  have hgC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x 5) := by
    have := contDiff_coord6 5
    fun_prop
  have hgp1 : ∀ x m, partial1 m (fun y : Fin 6 → ℝ => c0 + c1 * y 5) x = if m = 5 then c1 else 0 :=
    fun x m => by
    apply partial1_eq_of_hd (hgC2.contDiffAt.of_le (by norm_num)) m
    refine ((hasDerivAt_const (x m) c0).add ((hd_upd_y x m 5).const_mul c1)).congr_deriv ?_
    by_cases h : m = 5 <;> simp [h, Ne.symm]
  have hgp2 : ∀ x i j, partial2 j i (fun y : Fin 6 → ℝ => c0 + c1 * y 5) x = 0 := fun x i j => by
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => if i = 5 then c1 else 0 from
      funext fun y => hgp1 y i]; simp
  have hm := hA.mid_mem
  unfold mulAJ1_5; dsimp only
  exact aEncl_of_lower hA.valid (fun x hx => (hA.diff2 x hx).mul hgC2.contDiffAt) (siMem_mul56K
    hA.v_mem hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 0)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 1)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 2)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 3)
      hbv)
    (g1_zero (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (hA.g_mem 4)
      hbv)
    (g1_act (hA.diff2 _ hm) hgC2.contDiffAt (by rw [hgp1, ite_eq_left rfl]; exact hbg) hA.v_mem
      (hA.g_mem 5) hbv)
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 0 0) (hA.e_mem 0 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 0) (hA.e_mem 1 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 1 1) (hA.e_mem 1 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 0) (hA.e_mem 2 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 1) (hA.e_mem 2 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 2 2) (hA.e_mem 2 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 0) (hA.e_mem 3 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 1) (hA.e_mem 3 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 2) (hA.e_mem 3 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 3 3) (hA.e_mem 3 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 0) (hA.e_mem 4 0 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 1) (hA.e_mem 4 1 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 2) (hA.e_mem 4 2 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 3) (hA.e_mem 4 3 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_00 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)]) (by
      rw [hgp1, ite_eq_right (by decide)]) (hgp2 ξ 4 4) (hA.e_mem 4 4 ξ hξ) (hbvb ξ hξ))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 0) (hA.e_mem 5 0 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 0))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 1) (hA.e_mem 5 1 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 1))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 2) (hA.e_mem 5 2 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 2))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 3) (hA.e_mem 5 3 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 3))
    (fun ξ hξ => e2_10 (hA.diff2 ξ hξ) hgC2.contDiffAt (by rw [hgp1, ite_eq_right (by decide)])
      (hgp2 ξ 5 4) (hA.e_mem 5 4 ξ hξ) (hbvb ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ
      hξ 4))
    (fun ξ hξ => e2_11_diag (hA.diff2 ξ hξ) hgC2.contDiffAt (hA.e_mem 5 5 ξ hξ) (hbvb ξ hξ) (by
      rw [hgp2]
      exact hbh) (hVA ξ hξ) (by
        rw [hgp1, ite_eq_left rfl]
        exact hbp) (hPA ξ hξ 5))

/-- Soundness of `mulAJ1_k` for arbitrary affine factor `c0 + c1 * x k` (general `k : Nat`). -/
theorem mulAJ1_dispatch_encl (k : Nat) {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) (c0 c1 : ℝ) {VA bv bg bvb bp bh : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b ⟨if k < 6 then k else 5, by split_ifs <;> omega⟩))
    (hbg : siMem bg c1)
    (hbvb : ∀ x, boxMemV2 b x → siMem bvb (c0 + c1 * x ⟨if k < 6 then k else 5, by split_ifs <;>
      omega⟩))
    (hbp : siMem bp c1) (hbh : siMem bh 0) :
    AEncl b (fun x => f x * (c0 + c1 * x ⟨if k < 6 then k else 5, by split_ifs <;> omega⟩))
      (match k with
       | 0 => mulAJ1_0 A VA PA bv bg bvb bp bh
       | 1 => mulAJ1_1 A VA PA bv bg bvb bp bh
       | 2 => mulAJ1_2 A VA PA bv bg bvb bp bh
       | 3 => mulAJ1_3 A VA PA bv bg bvb bp bh
       | 4 => mulAJ1_4 A VA PA bv bg bvb bp bh
       | _ => mulAJ1_5 A VA PA bv bg bvb bp bh) := by
  match k with
  | 0 => exact mulAJ1_0_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | 1 => exact mulAJ1_1_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | 2 => exact mulAJ1_2_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | 3 => exact mulAJ1_3_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | 4 => exact mulAJ1_4_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | 5 => exact mulAJ1_5_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh
  | n + 6 =>
    have hi : (⟨if n + 6 < 6 then n + 6 else 5, by split_ifs <;> omega⟩ : Fin 6) = 5 := by ext; simp
    rw [hi] at hbv hbvb ⊢
    exact mulAJ1_5_encl hA c0 c1 hVA hPA hbv hbg hbvb hbp hbh

theorem mulByYk_encl (k : Fin 6) {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {VA : SI} {PA : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x)) :
    AEncl b (fun x => f x * x k)
      (mulByYk k.val (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) ((mkSBox56 b).c.get k) A
        VA PA) := by
  have hb := mkSBox56_ok hA.valid
  have hY : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) (x k)
    :=
    fun x hx => siMem_ziInfA (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  unfold mulByYk
  rcases fin6_m k with rfl | rfl | rfl | rfl | rfl | rfl
  · convert mulAJ1_0_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 0) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring
  · convert mulAJ1_1_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 1) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring
  · convert mulAJ1_2_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 2) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring
  · convert mulAJ1_3_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 3) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring
  · convert mulAJ1_4_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 4) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring
  · convert mulAJ1_5_encl hA 0 1 hVA hPA (by simpa using hb.c_mem 5) aOne_mem
      (fun x hx => by simpa using hY x hx) aOne_mem siMem_zero using 1
    funext x
    ring

end Kepler.Nli.Engines.RestCompact
