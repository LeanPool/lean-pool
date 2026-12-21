/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.BrownianBurke
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Intertwining
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! # Invariance of the multiline process (node SH4)

Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5, Theorem 7.9): if
`Z⁰, …, Zⁿ⁻¹` are independent two-sided Brownian motions with drifts `λ₀ < ⋯ < λₙ₋₁` and the
driving path `B` is an independent Brownian motion with drift `a < λ₀` (same diffusion
coefficient), then the outputs `D(Zʲ, Bʲ)` of the multiline step (7.13) are again independent
Brownian motions with drifts `λⱼ`. The proof iterates the two-line Burke theorem, as in SS23b:
the first line is replaced by `(D(Z⁰, B), R(Z⁰, B))`, an independent pair, and the induction
continues with `R(Z⁰, B)` as driving path for the remaining lines. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

/-- Extension of a finite tuple of paths to a sequence (junk value `0` beyond `n`). -/
@[expose] noncomputable def extSeq {n : ℕ} (Z : Fin n → C(ℝ, ℝ)) : ℕ → C(ℝ, ℝ) :=
  fun j => if h : j < n then Z ⟨j, h⟩ else 0

theorem extSeq_of_lt {n : ℕ} (Z : Fin n → C(ℝ, ℝ)) {j : ℕ} (h : j < n) :
    extSeq Z j = Z ⟨j, h⟩ := by
  simp [extSeq, h]

theorem seqShift_extSeq {n : ℕ} (Z : Fin (n + 1) → C(ℝ, ℝ)) :
    seqShift (extSeq Z) = extSeq (Fin.tail Z) := by
  funext j
  by_cases h : j < n
  · rw [seqShift, extSeq_of_lt _ (by omega : j + 1 < n + 1), extSeq_of_lt _ h]
    rfl
  · simp [seqShift, extSeq, h]

theorem measurable_extSeq_apply {n : ℕ} (j : ℕ) :
    Measurable (fun Z : Fin n → C(ℝ, ℝ) => extSeq Z j) := by
  by_cases h : j < n
  · simp only [extSeq, h, dite_true]
    exact measurable_pi_apply _
  · simp only [extSeq, h, dite_false]
    exact measurable_const

/-- The multiline step on a finite tuple: `(B, Z) ↦ (D(Zʲ, Bʲ))ⱼ`. -/
@[expose] noncomputable def multilineMap (n : ℕ) (p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :
    Fin n → C(ℝ, ℝ) :=
  fun i => multiline p.1 (extSeq p.2) i

private theorem measurable_dualSeq_ext {n : ℕ} (j : ℕ) :
    Measurable (fun p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => dualSeq p.1 (extSeq p.2) j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    exact measurable_queueR.comp (((measurable_extSeq_apply j).comp measurable_snd).prodMk ih)

theorem measurable_multilineMap (n : ℕ) : Measurable (multilineMap n) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_queueD.comp
    (((measurable_extSeq_apply i).comp measurable_snd).prodMk (measurable_dualSeq_ext i))

/-- One line peeled off the multiline step. -/
theorem multilineMap_succ (n : ℕ) (B : C(ℝ, ℝ)) (Z : Fin (n + 1) → C(ℝ, ℝ)) :
    multilineMap (n + 1) (B, Z) =
      Fin.cons (queueD (Z 0) B) (multilineMap n (queueR (Z 0) B, Fin.tail Z)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [multilineMap, Fin.cons_zero, Fin.val_zero, multiline_zero, extSeq_of_lt Z
      (Nat.succ_pos n)]
    rfl
  · simp only [multilineMap, Fin.cons_succ, Fin.val_succ]
    have h := congrFun (multiline_shift B (extSeq Z)) j
    rw [seqShift_extSeq, extSeq_of_lt Z (Nat.succ_pos n)] at h
    rw [show (Fin.tail Z) = Fin.tail Z from rfl]
    exact (by simpa [seqShift] using h.symm : multiline B (extSeq Z) (j + 1) = _)

theorem pi_eq_map_cons (n : ℕ) (μ : Fin (n + 1) → Measure C(ℝ, ℝ))
    [∀ i, SigmaFinite (μ i)] :
    Measure.pi μ = ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map
      (fun q => Fin.cons q.1 q.2) := by
  have hmp := measurePreserving_piFinSuccAbove μ 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => C(ℝ, ℝ)) 0
  have hsymm : (fun q : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => (Fin.cons q.1 q.2 : Fin (n + 1) → _)) =
      e.symm := by
    funext q
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  simp only [Fin.succAbove_zero] at hmp
  rw [hsymm, ← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id]

/-- **SS23b Theorem 7.9** (node SH4): the multiline step preserves the product of Brownian laws
with drifts `λ`, when the driving path has drift `a` below every `λᵢ`. -/
theorem multilineMap_law {v : ℝ≥0} (hv : 0 < v) :
    ∀ (n : ℕ) (a : ℝ) (lam : Fin n → ℝ), (∀ i, a < lam i) →
      ((bmLaw v a).prod (Measure.pi fun i => bmLaw v (lam i))).map (multilineMap n) =
        Measure.pi fun i => bmLaw v (lam i)
  | 0, a, lam, _ => by
    have : Subsingleton (Fin 0 → C(ℝ, ℝ)) := inferInstance
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hs' : s = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      subst hs'
      rw [Measure.map_apply (measurable_multilineMap 0) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  | n + 1, a, lam, ha => by
    set μ : Fin (n + 1) → Measure C(ℝ, ℝ) := fun i => bmLaw v (lam i)
    set ν : Measure C(ℝ, ℝ) := bmLaw v a
    set πt : Measure (Fin n → C(ℝ, ℝ)) := Measure.pi fun j : Fin n => μ j.succ
    have IH := multilineMap_law hv n a (fun j => lam j.succ) (fun j => ha _)
    set cons : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → (Fin (n + 1) → C(ℝ, ℝ)) :=
      fun q => Fin.cons q.1 q.2
    have hcons : Measurable cons := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [cons] using measurable_fst
      · simp only [cons, Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hpi : Measure.pi μ = ((μ 0).prod πt).map cons := pi_eq_map_cons n μ
    have hΦ := measurable_multilineMap n
    have hΦ' := measurable_multilineMap (n + 1)
    have hassoc := (MeasurableEquiv.prodAssoc (α := C(ℝ, ℝ)) (β := C(ℝ, ℝ))
      (γ := Fin n → C(ℝ, ℝ))).measurable
    -- The composite identity behind the induction step.
    have hcomp : multilineMap (n + 1) ∘ Prod.map id cons ∘ MeasurableEquiv.prodAssoc =
        cons ∘ Prod.map id (multilineMap n) ∘ MeasurableEquiv.prodAssoc ∘
          Prod.map queuePair id := by
      funext q
      obtain ⟨⟨B, Z0⟩, Zt⟩ := q
      simp only [Function.comp_apply, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
        Equiv.prodAssoc_apply, Prod.map, id, cons, queuePair]
      rw [multilineMap_succ]
      simp
    have hburke : ((ν.prod (μ 0)).prod πt).map (Prod.map queuePair id) =
        ((μ 0).prod ν).prod πt := by
      rw [← Measure.map_prod_map _ _ measurable_queuePair measurable_id, Measure.map_id,
        burke_pair hv (ha 0)]
    change (ν.prod (Measure.pi μ)).map (multilineMap (n + 1)) = Measure.pi μ
    calc (ν.prod (Measure.pi μ)).map (multilineMap (n + 1))
        = (((ν.prod (μ 0)).prod πt).map
            (multilineMap (n + 1) ∘ Prod.map id cons ∘ MeasurableEquiv.prodAssoc)) := by
          rw [hpi, ← Measure.map_id (μ := ν), Measure.map_prod_map _ _ measurable_id hcons,
            Measure.map_id, ← Measure.prodAssoc_prod, Measure.map_map (measurable_id.prodMap hcons)
            hassoc, Measure.map_map hΦ' ((measurable_id.prodMap hcons).comp hassoc)]
      _ = (((((ν.prod (μ 0)).prod πt).map (Prod.map queuePair id)).map
            MeasurableEquiv.prodAssoc).map (Prod.map id (multilineMap n))).map cons := by
          rw [hcomp, Measure.map_map hassoc (measurable_queuePair.prodMap measurable_id),
            Measure.map_map (measurable_id.prodMap hΦ)
              (hassoc.comp (measurable_queuePair.prodMap measurable_id)),
            Measure.map_map hcons ((measurable_id.prodMap hΦ).comp
              (hassoc.comp (measurable_queuePair.prodMap measurable_id)))]
      _ = Measure.pi μ := by
          rw [hburke, Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hΦ,
            Measure.map_id, IH, hpi]

end KPZIdentification.StationaryHorizon
