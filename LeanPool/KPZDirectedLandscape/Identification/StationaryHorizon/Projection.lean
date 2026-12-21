/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.MulticlassBurke
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded

/-! # Projection (consistency) of the multiclass measures (node SH6, future-sup form)

Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5, Lemma 3.6(ii)): if
`η ∼ µ^(λ₀,…,λₙ₋₁)`, then every subtuple `(η^{φ 0}, …, η^{φ (m-1)})` (with `φ` strictly
increasing) has law `µ^(λ ∘ φ)`.

The multiclass map has the recursive structure `D⁽ⁿ⁺¹⁾(Z) = (Z⁰, (D(ξʳ, Z⁰))ᵣ)` with
`ξ = D⁽ⁿ⁾(Z¹, …, Zⁿ)` (SS23b (3.10)). Removing the line `0` is then exactly one step of the
Markov chain (7.14) driven by `Z⁰`, which preserves `µ` by Theorem 7.11 (`mcLaw_rowStep`) — this
replaces SS23b's appeal to (7.12) and Theorem 7.9 in the proof of Lemma 3.6(ii), and uses the same
two ingredients. Removing a line `r + 1` commutes with the recursive structure and is handled by
induction. A general subtuple is a composition of single removals. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

/-- The recursive structure map `(B, ξ) ↦ (B, (D(ξʳ, B))ᵣ)`. -/
@[expose] noncomputable def consStep (n : ℕ) (p : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :
    Fin (n + 1) → C(ℝ, ℝ) :=
  Fin.cons p.1 (rowStep n p)

theorem measurable_consStep (n : ℕ) : Measurable (consStep n) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [consStep] using measurable_fst
  · simp only [consStep, Fin.cons_succ]
    exact (measurable_pi_apply j).comp (measurable_rowStep n)

theorem multiclassMap_succ (n : ℕ) (Z : Fin (n + 1) → C(ℝ, ℝ)) :
    multiclassMap (n + 1) Z = consStep n (Z 0, multiclassMap n (Fin.tail Z)) := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · simp only [multiclassMap, consStep, Fin.cons_zero, Fin.val_zero, iterD_zero,
      extSeq_of_lt Z (Nat.succ_pos n)]
    rfl
  · simp only [multiclassMap, consStep, Fin.cons_succ, Fin.val_succ, rowStep, iterD_succ,
      seqShift_extSeq, extSeq_of_lt Z (Nat.succ_pos n)]
    rfl

/-- The law recursion `µ^λ = (bm(λ₀) ⊗ µ^(λ₁,…)) ∘ consStep⁻¹`. -/
theorem mcLaw_succ (v : ℝ≥0) {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    mcLaw v lam = ((bmLaw v (lam 0)).prod (mcLaw v fun j : Fin n => lam j.succ)).map
      (consStep n) := by
  have hM := measurable_multiclassMap n
  have hcons : Measurable (fun q : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) =>
      (Fin.cons q.1 q.2 : Fin (n + 1) → C(ℝ, ℝ))) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp measurable_snd
  rw [mcLaw, pi_eq_map_cons n, Measure.map_map (measurable_multiclassMap (n + 1)) hcons, mcLaw,
    ← Measure.map_id (μ := bmLaw v (lam 0)), Measure.map_prod_map _ _ measurable_id hM,
    Measure.map_map (measurable_consStep n) (measurable_id.prodMap hM), Measure.map_id]
  congr 1
  funext q
  simp only [Function.comp_apply, Prod.map, id, multiclassMap_succ, Fin.cons_zero, Fin.tail_cons]

/-- Removing line `0` (one Markov step driven by `Z⁰`, SS23b Theorem 7.11). -/
theorem mcLaw_map_tail {v : ℝ≥0} (hv : 0 < v) {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) :
    (mcLaw v lam).map (fun η j => η (Fin.succAbove 0 j)) = mcLaw v (lam ∘ Fin.succAbove 0) := by
  have htail : Measurable (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove 0 j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [mcLaw_succ, Measure.map_map htail (measurable_consStep n)]
  have hfun : (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove 0 j)) ∘ consStep n =
      rowStep n := by
    funext p j
    simp [consStep]
  have hlam' : (lam ∘ Fin.succAbove 0) = fun j : Fin n => lam j.succ := by
    funext j; simp
  rw [hfun, hlam']
  exact mcLaw_rowStep hv (hlam.comp (Fin.strictMono_succ)) fun j =>
    hlam (Fin.succ_pos j)

/-- Removing a line `r + 1` commutes with the recursive structure. -/
private theorem consStep_succAbove_succ {n : ℕ} (i : Fin (n + 1))
    (p : C(ℝ, ℝ) × (Fin (n + 1) → C(ℝ, ℝ))) :
    (fun j => consStep (n + 1) p (Fin.succAbove i.succ j)) =
      consStep n (p.1, fun j => p.2 (Fin.succAbove i j)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [consStep]
  · simp [consStep, rowStep]

/-- Removal of a single line (SS23b Lemma 3.6(ii), the inductive step). -/
theorem mcLaw_map_succAbove {v : ℝ≥0} (hv : 0 < v) :
    ∀ {n : ℕ} {lam : Fin (n + 1) → ℝ}, StrictMono lam → ∀ i : Fin (n + 1),
      (mcLaw v lam).map (fun η j => η (Fin.succAbove i j)) = mcLaw v (lam ∘ Fin.succAbove i)
  | 0, lam, hlam, i => by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
    subst hi
    exact mcLaw_map_tail hv hlam
  | n + 1, lam, hlam, i => by
    refine Fin.cases (mcLaw_map_tail hv hlam) (fun i => ?_) i
    have hrem (k : ℕ) (r : Fin (k + 1)) :
        Measurable (fun η : Fin (k + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove r j)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    have IH := mcLaw_map_succAbove hv (n := n) (lam := fun j : Fin (n + 1) => lam j.succ)
      (hlam.comp Fin.strictMono_succ) i
    have hfun : (fun η : Fin (n + 2) → C(ℝ, ℝ) => fun j => η (Fin.succAbove i.succ j)) ∘
        consStep (n + 1) = consStep n ∘ Prod.map id
          (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove i j)) := by
      funext p
      exact consStep_succAbove_succ i p
    conv_lhs => rw [mcLaw_succ, Measure.map_map (hrem _ _) (measurable_consStep (n + 1)), hfun,
      ← Measure.map_map (measurable_consStep n) (measurable_id.prodMap (hrem _ _)),
      ← Measure.map_prod_map _ _ measurable_id (hrem _ _), Measure.map_id, IH]
    rw [mcLaw_succ (lam := lam ∘ Fin.succAbove i.succ)]
    congr 3
    funext j
    simp [Fin.succ_succAbove_succ]

private theorem exists_factor_succAbove {m n : ℕ} {φ : Fin m → Fin (n + 1)} (hφ : StrictMono φ)
    {i : Fin (n + 1)} (hi : i ∉ Set.range φ) :
    ∃ ψ : Fin m → Fin n, StrictMono ψ ∧ φ = Fin.succAbove i ∘ ψ := by
  have hex (j : Fin m) : ∃ z, i.succAbove z = φ j :=
    Fin.exists_succAbove_eq fun h => hi ⟨j, h⟩
  choose ψ hψ using hex
  refine ⟨ψ, fun a b hab => ?_, funext fun j => (hψ j).symm⟩
  have := hφ hab
  rw [← hψ a, ← hψ b] at this
  exact (Fin.strictMono_succAbove i).lt_iff_lt.1 this

/-- **SS23b Lemma 3.6(ii)** (consistency), node SH6(b) in future-sup form: every subtuple of a
`µ^λ`-distributed tuple, selected by a strictly increasing `φ`, has law `µ^(λ ∘ φ)`. -/
theorem mcLaw_map_comp {v : ℝ≥0} (hv : 0 < v) :
    ∀ {n m : ℕ} {lam : Fin n → ℝ}, StrictMono lam → ∀ {φ : Fin m → Fin n}, StrictMono φ →
      (mcLaw v lam).map (fun η j => η (φ j)) = mcLaw v (lam ∘ φ)
  | n, m, lam, hlam, φ, hφ => by
    by_cases hsurj : Function.Surjective φ
    · have hmn : m = n := by
        simpa using Fintype.card_congr (Equiv.ofBijective φ ⟨hφ.injective, hsurj⟩)
      subst hmn
      have hid : φ = id := (hφ.range_inj_of_wellFoundedLT strictMono_id).1
        (by rw [hsurj.range_eq, Set.range_id])
      subst hid
      exact Measure.map_id
    · obtain ⟨i, hi⟩ := not_forall.1 hsurj
      cases n with
      | zero => exact i.elim0
      | succ n =>
        obtain ⟨ψ, hψ, rfl⟩ := exists_factor_succAbove hφ (i := i) fun ⟨j, hj⟩ => hi ⟨j, hj⟩
        have hrem : Measurable (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove i j)) :=
          measurable_pi_iff.2 fun j => measurable_pi_apply _
        have hsel : Measurable (fun η : Fin n → C(ℝ, ℝ) => fun j => η (ψ j)) :=
          measurable_pi_iff.2 fun j => measurable_pi_apply _
        have h1 := mcLaw_map_succAbove hv hlam i
        have h2 := mcLaw_map_comp hv (hlam.comp (Fin.strictMono_succAbove i)) hψ
        have hcomp : (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η ((Fin.succAbove i ∘ ψ) j)) =
            (fun η : Fin n → C(ℝ, ℝ) => fun j => η (ψ j)) ∘
              (fun η : Fin (n + 1) → C(ℝ, ℝ) => fun j => η (Fin.succAbove i j)) := rfl
        rw [hcomp, ← Measure.map_map hsel hrem, h1, h2]
        rfl
termination_by n => n
decreasing_by all_goals omega

end KPZIdentification.StationaryHorizon
