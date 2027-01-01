/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Multiline

/-! # Multiclass Brownian Burke property (node SH5, future-sup form)

Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5):

* (3.11) the multiclass map `D⁽ⁿ⁾`: line `i` of `D⁽ⁿ⁾(Z)` is `D⁽ⁱ⁺¹⁾(Zⁱ, …, Z⁰)`;
* Definition 3.5: `µ^λ` is the image of independent Brownian motions with drifts
  `λ₀ < ⋯ < λₙ₋₁` under `D⁽ⁿ⁾` (here with any diffusion coefficient `v > 0`);
* **Theorem 7.11**: `µ^λ` is invariant under one step `η ↦ (D(ηⁱ, B))ᵢ` of the Markov chain
  (7.14), driven by an independent Brownian motion `B` (here with any drift `a < λ₀`).

The proof is SS23b's intertwining: `D(D⁽ⁱ⁺¹⁾(Z), B) = D⁽ⁱ⁺¹⁾(multiline output)` by (7.12)
(`queueD_iterD`), and the multiline step preserves the input law (Theorem 7.9,
`multilineMap_law`). -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

/-- The multiclass map `D⁽ⁿ⁾` of SS23b (3.11) on a finite tuple. -/
@[expose] noncomputable def multiclassMap (n : ℕ) (Z : Fin n → C(ℝ, ℝ)) : Fin n → C(ℝ, ℝ) :=
  fun i => iterD i (extSeq Z)

/-- SS23b's measure `µ^λ` (Definition 3.5), for diffusion coefficient `v`. -/
@[expose] noncomputable def mcLaw (v : ℝ≥0) {n : ℕ} (lam : Fin n → ℝ) :
    Measure (Fin n → C(ℝ, ℝ)) :=
  (Measure.pi fun i => bmLaw v (lam i)).map (multiclassMap n)

/-- One step of the Markov chain (SS23b (7.14)): every line is served by the same path. -/
@[expose] noncomputable def rowStep (n : ℕ) (p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :
    Fin n → C(ℝ, ℝ) :=
  fun i => queueD (p.2 i) p.1

theorem measurable_iterD (n : ℕ) {α : Type*} [MeasurableSpace α] {F : α → ℕ → C(ℝ, ℝ)}
    (hF : ∀ j, Measurable fun x => F x j) : Measurable fun x => iterD n (F x) := by
  induction n generalizing F with
  | zero => exact hF 0
  | succ n ih =>
    simp only [iterD_succ]
    exact measurable_queueD.comp ((ih (F := fun x => seqShift (F x)) fun j => hF (j + 1)).prodMk
      (hF 0))

theorem measurable_multiclassMap (n : ℕ) : Measurable (multiclassMap n) :=
  measurable_pi_iff.2 fun i => measurable_iterD i fun j => measurable_extSeq_apply j

theorem measurable_rowStep (n : ℕ) : Measurable (rowStep n) :=
  measurable_pi_iff.2 fun i => by
    change Measurable (fun p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => queueD (p.2 i) p.1)
    have hpair : Measurable (fun p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => (p.2 i, p.1)) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst
    exact measurable_queueD.comp hpair

instance {v : ℝ≥0} {n : ℕ} (lam : Fin n → ℝ) : IsProbabilityMeasure (mcLaw v lam) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_multiclassMap n).aemeasurable).2 inferInstance

/-- Extension of finitely many slopes to a sequence. -/
@[expose] noncomputable def extLam {n : ℕ} (lam : Fin n → ℝ) : ℕ → ℝ :=
  fun j => if h : j < n then lam ⟨j, h⟩ else 0

theorem slopesUpTo_extSeq {n : ℕ} {Z : Fin n → C(ℝ, ℝ)} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    (hZ : ∀ i, HasSlope (Z i) (lam i)) (i : Fin n) : SlopesUpTo (extSeq Z) (extLam lam) i := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hjn : j < n := lt_of_le_of_lt hj i.isLt
    simp only [extSeq_of_lt Z hjn, extLam, hjn, dite_true]
    exact hZ _
  · have hjn : j + 1 < n := by omega
    simp only [extLam, hjn, (by omega : j < n), dite_true]
    exact hlam (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))

theorem ae_pi_hasSlope {v : ℝ≥0} (hv : 0 < v) {n : ℕ} (lam : Fin n → ℝ) :
    ∀ᵐ Z ∂(Measure.pi fun i => bmLaw v (lam i)), ∀ i, HasSlope (Z i) (lam i) := by
  refine ae_all_iff.2 fun i => ?_
  exact (measurePreserving_eval (fun i => bmLaw v (lam i)) i).quasiMeasurePreserving.ae
    (ae_bmLaw_hasSlope hv)

/-- The deterministic intertwining `T^B ∘ D⁽ⁿ⁾ = D⁽ⁿ⁾ ∘ S^B` of SS23b's proof of Theorem 7.11. -/
theorem rowStep_multiclassMap {n : ℕ} {B : C(ℝ, ℝ)} {Z : Fin n → C(ℝ, ℝ)} {a : ℝ}
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a < lam i) (hB : HasSlope B a)
    (hZ : ∀ i, HasSlope (Z i) (lam i)) :
    rowStep n (B, multiclassMap n Z) = multiclassMap n (multilineMap n (B, Z)) := by
  funext i
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have ha0 : a < extLam lam 0 := by
    simp only [extLam, hn, dite_true]
    exact ha _
  simp only [rowStep, multiclassMap]
  rw [queueD_iterD hB ha0 (slopesUpTo_extSeq hlam hZ i)]
  refine iterD_congr fun j hj => ?_
  have hjn : j < n := lt_of_le_of_lt hj i.isLt
  rw [extSeq_of_lt _ hjn]
  rfl

/-- **Multiclass Brownian Burke property** (SS23b Theorem 7.11), node SH5 in future-sup form:
`µ^λ` is invariant under one queueing step driven by an independent Brownian motion of drift
`a < λᵢ`. -/
theorem mcLaw_rowStep {v : ℝ≥0} (hv : 0 < v) {n : ℕ} {a : ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (ha : ∀ i, a < lam i) :
    ((bmLaw v a).prod (mcLaw v lam)).map (rowStep n) = mcLaw v lam := by
  have hM := measurable_multiclassMap n
  rw [mcLaw, ← Measure.map_id (μ := bmLaw v a), Measure.map_prod_map _ _ measurable_id hM,
    Measure.map_map (measurable_rowStep n) (measurable_id.prodMap hM)]
  conv_rhs => rw [← multilineMap_law hv n a lam ha, Measure.map_map hM (measurable_multilineMap n)]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ p ∂((bmLaw v a).prod (Measure.pi fun i => bmLaw v (lam i))), HasSlope p.1 a :=
    Measure.quasiMeasurePreserving_fst.ae (ae_bmLaw_hasSlope hv)
  have h2 : ∀ᵐ p ∂((bmLaw v a).prod (Measure.pi fun i => bmLaw v (lam i))),
      ∀ i, HasSlope (p.2 i) (lam i) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pi_hasSlope hv lam)
  filter_upwards [h1, h2] with p hp1 hp2
  exact rowStep_multiclassMap hlam ha hp1 hp2

end KPZIdentification.StationaryHorizon
