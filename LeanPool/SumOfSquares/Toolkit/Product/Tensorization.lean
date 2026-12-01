/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Product.Replacement
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Replacing the coordinates one at a time

For a finite probability space `(Ω, μ)`, `q = 2s`, `s ≥ 2`, constants `a, ω > 0` with
`a² (1 + ω)^{q-2} ≤ 1`, `β = a (1 + 1/ω)`, and `θ`, the hybrid at stage `D ⊆ ι` is
`F_D = ∑_{S ⊆ D} β^{q|S|} E_p[(op (hk D S) p)^q]` (`SoS.FinProb.hyb`) over the hybrid space, with
the kernels (`SoS.FinProb.hk`) `θ Lᵢ` on `S`, the encoding by signs followed by cube noise `θ` on
`D \ S`, and the noise `T_{aθ}` off `D`.

* `SoS.FinProb.isSumSq_step`: replacing one coordinate is a sum of squares; it is the local
  replacement (`SoS.FinProb.isSumSq_local`) for the function `G' = T_θ G` of that coordinate.
* `SoS.FinProb.isSumSq_hyb_sub`: `F_D - F_∅` is a sum of squares, by adding the coordinates of
  `D` one at a time; `F_∅ = E[(T_{aθ} f)^q]` (`SoS.FinProb.hyb_empty`) and
  `F_ι = ∑_S (βθ)^{q|S|} E_p[(op k_S p)^q]` (`SoS.FinProb.hyb_univ`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι σ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

omit [DecidableEq Ω] in
/-- The mean of `G' = m + θ (G - m)`, `m = E G`, is `m`. -/
private theorem mean_noise (G : Ω → MvPolynomial σ ℝ) (θ : ℝ) :
    P.mean (fun v ↦ P.mean G + C θ * (G v - P.mean G)) = P.mean G := by
  have e : P.mean (fun v ↦ P.mean G + C θ * (G v - P.mean G)) =
      P.mean G * ∑ v, C (P.μ v) + C θ * ∑ v, C (P.μ v) * (G v - P.mean G) := by
    rw [mean, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [e, P.sum_C_μ, P.sum_C_μ_mul_sub_mean, mul_one, mul_zero, add_zero]

/-- Averaging the coordinate `j` first. -/
private theorem avg_hw_update (j : ι) (F : (ι → Ω × (Ω → Bool)) → MvPolynomial σ ℝ) :
    avg P.hw F = avg P.hw (fun p ↦ ∑ c, C (P.hw c) * F (Function.update p j c)) := by
  rw [avg_update, P.sum_hw, C_1, one_mul]

/-- **One step of the replacement**, at the coordinate `j`: with the other kernels arbitrary,
`E[(op (enc θ at j))^q] + β^q E[(op (θ L at j))^q] - E[(op (T_{aθ} at j))^q]` is a sum of
squares. -/
theorem isSumSq_step (k : ι → Ω × (Ω → Bool) → Ω → ℝ) (j : ι) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (avg P.hw (fun p ↦ op (Function.update k j (P.kEnc θ)) p ^ (2 * s)) +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) *
        avg P.hw (fun p ↦ op (Function.update k j (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) -
      avg P.hw (fun p ↦ op (Function.update k j (lift (P.kT (a * θ)))) p ^ (2 * s))) := by
  rw [P.avg_hw_update j, P.avg_hw_update j (fun p ↦ op (Function.update k j
      (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)),
    P.avg_hw_update j (fun p ↦ op (Function.update k j (lift (P.kT (a * θ)))) p ^ (2 * s)),
    ← avg_mul_left, ← avg_add, ← avg_sub]
  refine isSumSq_avg P.hw P.hw_nonneg fun p ↦ ?_
  set G : Ω → MvPolynomial (ι → Ω) ℝ := fun v ↦ opRest k j p v with hG
  set G' : Ω → MvPolynomial (ι → Ω) ℝ := fun v ↦ P.mean G + C θ * (G v - P.mean G) with hG'
  have hm : P.mean G' = P.mean G := P.mean_noise G θ
  have hsplit : ∀ (kj : Ω × (Ω → Bool) → Ω → ℝ) (c : Ω × (Ω → Bool)),
      op (Function.update k j kj) (Function.update p j c) = ∑ v, C (kj c v) * G v := by
    intro kj c
    rw [op_update_kernel, Function.update_self]
    exact sum_congr rfl fun v _ ↦ by rw [opRest_update]
  have hE : ∀ c : Ω × (Ω → Bool), op (Function.update k j (P.kEnc θ)) (Function.update p j c) =
      P.mean G' + ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (c.2 v)) * (G' v - P.mean G') := by
    intro c
    rw [hsplit, show c = (c.1, c.2) from rfl, P.sum_kEnc_mul, hm, mul_sum]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [hG']
    ring
  have hL : ∀ c : Ω × (Ω → Bool),
      op (Function.update k j (fun c w ↦ θ * P.kL c.1 w)) (Function.update p j c) =
        G' c.1 - P.mean G' := by
    intro c
    rw [hsplit, hm]
    simp only [map_mul, mul_assoc, ← mul_sum, P.sum_kL_mul, hG']
    ring
  have hT : ∀ c : Ω × (Ω → Bool),
      op (Function.update k j (lift (P.kT (a * θ)))) (Function.update p j c) =
        P.mean G' + C a * (G' c.1 - P.mean G') := by
    intro c
    rw [hsplit, hm]
    simp only [lift]
    rw [P.sum_kT_mul]
    simp only [hG', map_mul]
    ring
  simp only [hE, hL, hT]
  rw [P.sum_hw_snd (fun ε ↦ (P.mean G' + ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) *
      (G' v - P.mean G')) ^ (2 * s)), P.sum_hw_fst (fun x ↦ (G' x - P.mean G') ^ (2 * s)),
    P.sum_hw_fst (fun x ↦ (P.mean G' + C a * (G' x - P.mean G')) ^ (2 * s))]
  exact P.isSumSq_local G' hs ha hω h

/-- The kernels of the hybrid at stage `D`, with branch `S ⊆ D`: `θ Lᵢ` on `S`, the encoding by
signs followed by cube noise `θ` on `D \ S`, and the noise `T_{aθ}` off `D`. -/
noncomputable def hk (a θ : ℝ) (D S : Finset ι) (i : ι) : Ω × (Ω → Bool) → Ω → ℝ :=
  if i ∈ S then fun c w ↦ θ * P.kL c.1 w else if i ∈ D then P.kEnc θ else lift (P.kT (a * θ))

/-- The hybrid at stage `D`: `F_D = ∑_{S ⊆ D} β^{q|S|} E_p[(op (hk D S) p)^q]`. -/
noncomputable def hyb (a θ β : ℝ) (q : ℕ) (D : Finset ι) : MvPolynomial (ι → Ω) ℝ :=
  ∑ S ∈ D.powerset, C (β ^ (q * S.card)) * avg P.hw (fun p ↦ op (P.hk a θ D S) p ^ q)

/-- **Adding a coordinate**: `F_{D ∪ {j}} - F_D` is a sum of squares, for `j ∉ D`. -/
private theorem isSumSq_hyb_insert {D : Finset ι} {j : ι} (hj : j ∉ D) {s : ℕ} (hs : 2 ≤ s)
    {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) -
      P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D) := by
  set β := a * (1 + ω⁻¹)
  have hβ : 0 ≤ β := by positivity
  rw [hyb, hyb, sum_powerset_insert hj, add_sub_right_comm, ← sum_sub_distrib, ← sum_add_distrib]
  refine IsSumSq.sum fun S hS ↦ ?_
  have hjS : j ∉ S := fun h ↦ hj (mem_powerset.1 hS h)
  have h1 : P.hk a θ (insert j D) S = Function.update (P.hk a θ D S) j (P.kEnc θ) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk, hjS]
    · simp [hk, hij]
  have h2 : P.hk a θ (insert j D) (insert j S) =
      Function.update (P.hk a θ D S) j (fun c w ↦ θ * P.kL c.1 w) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk]
    · simp [hk, hij]
  have h3 : P.hk a θ D S = Function.update (P.hk a θ D S) j (lift (P.kT (a * θ))) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk, hjS, hj]
    · simp [Function.update_of_ne hij]
  have h3' : avg P.hw (fun p ↦ op (P.hk a θ D S) p ^ (2 * s)) =
      avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (lift (P.kT (a * θ)))) p ^ (2 * s)) :=
    by rw [← h3]
  rw [h1, h2, card_insert_of_notMem hjS, h3']
  have hst := P.isSumSq_step (P.hk a θ D S) j hs ha hω h θ
  have e : C (β ^ (2 * s * S.card)) *
        avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (P.kEnc θ)) p ^ (2 * s)) -
      C (β ^ (2 * s * S.card)) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
        (lift (P.kT (a * θ)))) p ^ (2 * s)) +
      C (β ^ (2 * s * (S.card + 1))) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
        (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) =
      C (β ^ (2 * s * S.card)) *
        (avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (P.kEnc θ)) p ^ (2 * s)) +
          C (β ^ (2 * s)) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
            (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) -
          avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
            (lift (P.kT (a * θ)))) p ^ (2 * s))) := by
    rw [mul_add, mul_one, pow_add, map_mul]
    ring
  rw [e]
  exact (isSumSq_C (by positivity)).mul hst

/-- **Telescoping**: `F_D - F_∅` is a sum of squares. -/
theorem isSumSq_hyb_sub (D : Finset ι) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [sub_self]
    simp
  | insert j D hj ih =>
    have e : P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) -
        P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅ =
        (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D) +
          (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅) := by ring
    rw [e]
    exact (P.isSumSq_hyb_insert hj hs ha hω h θ).add ih

/-- An average over the hybrid space of a function of the first components. -/
private theorem avg_hw_fst (F : (ι → Ω) → MvPolynomial σ ℝ) :
    avg P.hw (fun p ↦ F (fun i ↦ (p i).1)) = P.expect F := by
  have hc : (2 ^ Fintype.card Ω : ℝ)⁻¹ ^ Fintype.card ι *
      ((Fintype.card (ι → Ω → Bool) : ℝ)) = 1 := by
    rw [mul_comm, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  simp only [P.avg_hw, sum_const, card_univ, nsmul_eq_mul]
  refine congrArg P.expect (funext fun x ↦ ?_)
  rw [← map_natCast (C : ℝ →+* MvPolynomial σ ℝ), ← mul_assoc, ← map_mul, hc, C_1, one_mul]

/-- `F_∅ = E[(T_{aθ} f)^q]`. -/
theorem hyb_empty (a θ β : ℝ) (q : ℕ) :
    P.hyb a θ β q (∅ : Finset ι) = P.expect (fun x ↦ P.noise (a * θ) x ^ q) := by
  rw [hyb, powerset_empty, sum_singleton, card_empty, mul_zero, pow_zero, C_1, one_mul]
  exact P.avg_hw_fst (fun x ↦ P.noise (a * θ) x ^ q)

/-- `F_ι = ∑_S (βθ)^{q|S|} E_p[(op (L on S, encoding with noise θ off S) p)^q]`. -/
theorem hyb_univ (a θ β : ℝ) (q : ℕ) :
    P.hyb a θ β q (univ : Finset ι) = ∑ S : Finset ι, C ((β * θ) ^ (q * S.card)) *
      avg P.hw (fun p ↦ op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ q) := by
  rw [hyb, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  have e : ∀ p : ι → Ω × (Ω → Bool), op (P.hk a θ univ S) p =
      C (θ ^ S.card) * op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p := fun p ↦ by
    have h : P.hk a θ univ S = fun i c w ↦ (if i ∈ S then θ else 1) *
        (if i ∈ S then lift P.kL else P.kEnc θ) c w := by
      funext i c w
      by_cases hi : i ∈ S <;> simp [hk, hi, lift]
    rw [h, op_smul, prod_ite_mem, univ_inter, prod_const]
  simp only [e, mul_pow, ← map_pow, ← pow_mul, mul_comm S.card q]
  simp only [map_mul, mul_assoc, avg_mul_left]

end FinProb

end SoS
