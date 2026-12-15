/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ActualRoofHomothetyConverse
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateBothVariables
public import LeanPool.FermiWindowDepletion.C181Broader.CanonicalHardHomothety
import all LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import all LeanPool.FermiWindowDepletion.C181Broader.UncenteredFermiWeakBM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fermi Hard Shape Rigidity -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace C181Broader

private theorem translate_footprint_homothety {d : ℕ} {K L : Set ((Fin d → ℝ) × ℝ)}
    {P Q : Set (PhysicalSpace d)} {b : ℝ} {v : (Fin d → ℝ) × ℝ}
    (p : Prod.fst '' K = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' P)
    (q : Prod.fst '' L = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' Q)
    (body : L = (fun x => b • x + v) '' K) :
    Q = physicalTranslate ((WithLp.linearEquiv 2 ℝ (Fin d→ℝ)).symm v.1) (b • P) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d→ℝ)
  change Prod.fst '' K=e '' P at p
  change Prod.fst '' L=e '' Q at q
  ext y
  constructor
  · intro hy
    have has : e y ∈ Prod.fst '' L := q.symm ▸ mem_image_of_mem e hy
    obtain ⟨w, hw, fw⟩ := has
    rw [body] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    have seen : k.1 ∈ e '' P := p ▸ mem_image_of_mem Prod.fst hk
    obtain ⟨z, hz, match'⟩ := seen
    refine ⟨b • z, ⟨z, hz, rfl⟩, e.injective ?_⟩
    change e (e.symm v.1 + b • z)=e y
    rw [map_add, e.apply_symm_apply, map_smul, match', add_comm]
    exact fw
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have seen : e z ∈ Prod.fst '' K := p.symm ▸ mem_image_of_mem e hz
    obtain ⟨k, hk, fk⟩ := seen
    have lmem : b • k + v ∈ L := body.symm ▸ mem_image_of_mem _ hk
    have out : (b • k + v).1 ∈ e '' Q := q ▸ mem_image_of_mem Prod.fst lmem
    have same : (b • k + v).1=e (e.symm v.1 + b • z) := by
      change b • k.1 + v.1=_
      rw [map_add, e.apply_symm_apply, map_smul, fk, add_comm]
    rw [same] at out
    exact (e.injective.mem_set_image).mp out

private theorem unshift_homothety {d : ℕ} {F G : Set (PhysicalSpace d)} (p q v : PhysicalSpace d)
    (b : ℝ) (shift : physicalTranslate (-q) G = physicalTranslate v (b • physicalTranslate (-p)
      F)) :
    G = physicalTranslate (q + v-b • p) (b • F) := by
  ext z
  constructor
  · intro hz
    have h : -q + z ∈ physicalTranslate v (b • physicalTranslate (-p) F) :=
      shift ▸ mem_image_of_mem _ hz
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ := h
    change v + b • (-p + w)= -q + z at h
    refine ⟨b • w, ⟨w, hw, rfl⟩, ?_⟩
    change q + v-b • p + b • w=z
    rw [smul_add, smul_neg] at h
    exact (by rw [← add_neg_cancel_left q z, ← h];abel)
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have mh : v + b • (-p + w) ∈ physicalTranslate (-q) G := shift.symm ▸
      (show v + b • (-p + w) ∈ physicalTranslate v (b • physicalTranslate (-p) F) from
        ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩)
    obtain ⟨z, hz, same⟩ := mh
    change -q + z=v + b • (-p + w) at same
    change q + v-b • p + b • w ∈ G
    rw [smul_add, smul_neg] at same
    have restored : q + v-b • p + b • w=z := by rw [← add_neg_cancel_left q z, same];abel
    rwa [restored]

/-- Equality for the canonical (pre-probability) Fermi hard rate forces
actual positive homothety of the occupied physical bodies. No centering,
strict-BM postulate, or exogenous rate parameters. -/
theorem physicalHardRate_frequency_equality_imp_homothetic {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ha : IsCompact A) (ca : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (hf : ∀ i, IsCompact (F i)) (cf : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (sumF : F 2 = F 0 + F 1)
    (eq : (physicalHardRate A (F 0)) ^ ((d : ℝ) + 1)⁻¹ +
      (physicalHardRate A (F 1)) ^ ((d : ℝ) + 1)⁻¹ =
      (physicalHardRate A (F 2)) ^ ((d : ℝ) + 1)⁻¹) :
    ∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0) := by
  classical
  obtain ⟨a, haI⟩ := ai
  obtain ⟨p, hp⟩ := fi 0
  obtain ⟨q, hq⟩ := fi 1
  let c : Fin 3 → PhysicalSpace d := ![p, q, p + q]
  have hb : ∀ i, c i ∈ interior (F i) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · change p + q ∈ interior (F 2)
      rw [sumF];exact subset_interior_add (add_mem_add hp hq)
  let D := physicalTranslate (-a) A
  let P i := physicalTranslate (-(c i)) (F i)
  obtain ⟨hc, cv, oz⟩ := centered_body ha ca haI
  have good (i : Fin 3) : IsCompact (P i) ∧ Convex ℝ (P i) ∧ (0 : PhysicalSpace d) ∈ interior (P i)
    :=
    centered_body (hf i) (cf i) (hb i)
  have add : P 2=P 0 + P 1 := by
    change physicalTranslate (-(p + q)) (F 2)=physicalTranslate (-p) (F 0) + physicalTranslate (-q)
      (F 1)
    rw [sumF, neg_add, shift_add_image]
  obtain ⟨J, act, K, main, plus⟩ := hardRoof_three_actual_bodies hd D hc cv oz P (fun i => (good
    i).1)
    (fun i => (good i).2.1) (fun i => (good i).2.2) add
  have rate (i : Fin 3) : IsCanonicalHardHoleRate A (F i) (J i) :=
    (canonical_rate_translate (-a) (-(c i)) A (F i) (J i)).mp
      (plane_action_rate_canonical hd D (P i) hc (good i).1 (main i).2.1 (main i).2.2.1)
  have mass (i : Fin 3) : volume.real (K i)=J i / 2 := (main i).2.2.2.2.2.2.2
  have pos (i : Fin 3) : 0<volume.real (K i) := by rw [mass];exact half_pos (main i).1
  have jj (i : Fin 3) : physicalHardRate A (F i)=J i := (rate i).limUnder_eq
  rw [jj, jj, jj] at eq
  let r := ((d : ℝ) + 1)⁻¹
  have rs (i : Fin 3) : (volume.real (K i))^r=(J i)^r / 2^r := by
    rw [mass, Real.div_rpow (main i).1.le (by norm_num : (0 : ℝ) ≤ 2)]
  have massEq : (volume.real (K 0))^r + (volume.real (K 1))^r=(volume.real (K 2))^r := by
    rw [rs, rs, rs, ← add_div, eq]
  obtain ⟨b, v, bp, id⟩ := actual_roof_positive_homothety_of_equal_BM (K 0) (K 1) (K 2)
    (main 0).2.2.2.1 (main 1).2.2.2.1 (main 2).2.2.2.1
    (main 0).2.2.2.2.2.1 (main 1).2.2.2.2.2.1 (pos 0) (pos 1) (pos 2) plus massEq
  let w := (WithLp.linearEquiv 2 ℝ (Fin d→ℝ)).symm v.1
  have shapeEq : P 1=physicalTranslate w (b • P 0) := translate_footprint_homothety
    (main 0).2.2.2.2.2.2.1 (main 1).2.2.2.2.2.2.1 id
  exact ⟨b, q + w-b • p, bp, unshift_homothety p q w b shapeEq⟩

end C181Broader
