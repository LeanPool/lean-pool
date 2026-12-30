/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.Pattern
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting twin patterns

`#twinData n d = P_n · (n-2)^{\underline d} · d^d · d! · (d-1)^d`, where `P_n = #{u < v}` with
`2 P_n + n = n²`. Consequently `n^(d-2) · #twinData n d · pairRatio (nd) (2d) → c_d`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

variable {n d : ℕ}

/-- The type of valid twin data as an explicit sigma type. -/
abbrev TwinSigma (n d : ℕ) :=
  Σ p : {p : Fin n × Fin n // p.1 < p.2},
    {ψ : Fin d → Fin n // Function.Injective ψ ∧ ∀ i, ψ i ≠ p.val.1 ∧ ψ i ≠ p.val.2} ×
      Σ a : Fin d → Fin d, {ρ : Fin d → Fin d // Function.Injective ρ} ×
        {b : Fin d → Fin d // ∀ i, b i ≠ a i}

/-- Valid twin data correspond to the sigma type. -/
def twinSigmaEquiv : {D : TwinData n d // D.Valid} ≃ TwinSigma n d where
  toFun D := ⟨⟨(D.val.1, D.val.2.1), D.property.1⟩, ⟨D.val.2.2.1, D.property.2.1, D.property.2.2.1⟩,
    ⟨D.val.2.2.2.1, ⟨D.val.2.2.2.2.1, D.property.2.2.2.1⟩, ⟨D.val.2.2.2.2.2, D.property.2.2.2.2⟩⟩⟩
  invFun S := ⟨(S.1.val.1, S.1.val.2, S.2.1.val, S.2.2.1, S.2.2.2.1.val, S.2.2.2.2.val),
    S.1.property, S.2.1.property.1, S.2.1.property.2, S.2.2.2.1.property, S.2.2.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_lt_pairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n ^ 2 := by
  classical
  have h := two_mul_numLoops_add (fun _ : Fin n => (0 : Fin 1))
  have hf : (univ.filter fun x : Fin n => (fun _ : Fin n => (0 : Fin 1)) x = default) = univ :=
    filter_true_of_mem fun x _ => Subsingleton.elim _ _
  simp only [Fintype.card_fin, univ_unique, sum_singleton] at h
  rw [hf, card_univ, Fintype.card_fin] at h
  rw [← h, numLoops, loopLabels, Fintype.card_subtype]
  congr 3
  ext p
  simp

theorem card_avoid_embeddings {u v : Fin n} (huv : u ≠ v) :
    Fintype.card {ψ : Fin d → Fin n // Function.Injective ψ ∧ ∀ i, ψ i ≠ u ∧ ψ i ≠ v} =
      (n - 2).descFactorial d := by
  classical
  have e : {ψ : Fin d → Fin n // Function.Injective ψ ∧ ∀ i, ψ i ≠ u ∧ ψ i ≠ v} ≃
      (Fin d ↪ {x : Fin n // ¬ (x = u ∨ x = v)}) :=
    { toFun := fun ψ => ⟨fun i => ⟨ψ.val i, by
          rw [not_or]; exact ψ.property.2 i⟩, fun i j h => ψ.property.1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),
        fun i => not_or.mp (e i).property⟩
      left_inv := fun ψ => rfl
      right_inv := fun e => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, card_compl_pair huv.symm,
    Fintype.card_fin, Fintype.card_fin]

theorem card_injective_self :
    Fintype.card {ρ : Fin d → Fin d // Function.Injective ρ} = d.factorial := by
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
    Fintype.card_fin, Nat.descFactorial_self]

theorem card_avoid_pointwise (a : Fin d → Fin d) :
    Fintype.card {b : Fin d → Fin d // ∀ i, b i ≠ a i} = (d - 1) ^ d := by
  classical
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun i j => j ≠ a i)), Fintype.card_pi]
  simp only [Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin]
  rw [prod_const, card_univ, Fintype.card_fin]

/-- **The number of twin patterns.** -/
theorem card_twinData (n d : ℕ) :
    (twinData n d).card = Fintype.card {p : Fin n × Fin n // p.1 < p.2} *
      (n - 2).descFactorial d * (d ^ d * (d.factorial * (d - 1) ^ d)) := by
  classical
  have : (twinData n d).card = Fintype.card {D : TwinData n d // D.Valid} := by
    rw [Fintype.card_subtype]
    unfold twinData
    congr 1
  rw [this, Fintype.card_congr twinSigmaEquiv, Fintype.card_sigma]
  have hinner : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      Fintype.card ({ψ : Fin d → Fin n // Function.Injective ψ ∧ ∀ i, ψ i ≠ p.val.1 ∧
        ψ i ≠ p.val.2} × Σ a : Fin d → Fin d, {ρ : Fin d → Fin d // Function.Injective ρ} ×
          {b : Fin d → Fin d // ∀ i, b i ≠ a i}) =
        (n - 2).descFactorial d * (d ^ d * (d.factorial * (d - 1) ^ d)) := by
    intro p
    rw [Fintype.card_prod, card_avoid_embeddings p.property.ne, Fintype.card_sigma]
    simp only [Fintype.card_prod, card_injective_self, card_avoid_pointwise, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [sum_congr rfl fun p _ => hinner p, sum_const, card_univ, smul_eq_mul, mul_assoc]

/-- **Asymptotic pattern count.** Along `n → ∞` with `nd` even,
`n^(d-2) · pairRatio (nd) (2d) · #twinData n d → c_d`. -/
theorem tendsto_twinData_mass (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun i : {n // Even (n * d)} => ((i.val : ℝ) ^ (d - 2) *
      pairRatio (i.val * d) (2 * d)) * (twinData i.val d).card)
      (comap Subtype.val atTop) (𝓝 (twinConst d)) := by
  set l := comap (Subtype.val : {n // Even (n * d)} → ℕ) atTop
  have hn : Tendsto (fun i : {n // Even (n * d)} => i.val) l atTop := tendsto_comap
  have hnr : Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hNd : Tendsto (fun i : {n // Even (n * d)} => i.val * d) l atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (by omega)) hn
  -- the four factors
  have F1 := tendsto_pow_mul_pairRatio (fun i : {n // Even (n * d)} => i.val * d)
    (fun i => i.property) hNd (2 * d)
  have F2 : Tendsto (fun i : {n // Even (n * d)} =>
      (Fintype.card {p : Fin i.val × Fin i.val // p.1 < p.2} : ℝ) / (i.val : ℝ) ^ 2)
      l (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun i : {n // Even (n * d)} => (1 : ℝ) / 2 - 1 / (2 * (i.val : ℝ))) l
        (𝓝 (1 / 2)) := by
      have : Tendsto (fun i : {n // Even (n * d)} => 1 / (2 * (i.val : ℝ))) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hnr.const_mul_atTop (by norm_num))
      simpa using tendsto_const_nhds.sub this
    refine h0.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have h := card_lt_pairs i.val
    have h' : 2 * (Fintype.card {p : Fin i.val × Fin i.val // p.1 < p.2} : ℝ) + i.val =
        (i.val : ℝ) ^ 2 := by
      exact_mod_cast h
    have hpos : (0 : ℝ) < i.val := by exact_mod_cast hi
    field_simp
    linarith
  have F3 : Tendsto (fun i : {n // Even (n * d)} =>
      ((i.val - 2).descFactorial d : ℝ) / (i.val : ℝ) ^ d) l (𝓝 1) := by
    have hX : Tendsto (fun i : {n // Even (n * d)} => ((i.val - 2 : ℕ) : ℝ) / (i.val : ℝ)) l
        (𝓝 1) := by
      have h0 : Tendsto (fun i : {n // Even (n * d)} => (1 : ℝ) - 2 / (i.val : ℝ)) l (𝓝 1) := by
        have : Tendsto (fun i : {n // Even (n * d)} => 2 / (i.val : ℝ)) l (𝓝 0) :=
          tendsto_const_nhds.div_atTop hnr
        simpa using tendsto_const_nhds.sub this
      refine h0.congr' ?_
      filter_upwards [hn.eventually (eventually_ge_atTop 2)] with i hi
      have hpos : (0 : ℝ) < i.val := by exact_mod_cast (by omega : 0 < i.val)
      rw [Nat.cast_sub hi]
      field_simp
      push_cast
      ring
    have hc := tendsto_choose_div_pow (fun i : {n // Even (n * d)} => i.val - 2)
      (fun i => (i.val : ℝ)) hnr 1 hX d
    have := hc.const_mul (d.factorial : ℝ)
    rw [one_pow, mul_one_div, div_self (by positivity)] at this
    refine this.congr fun i => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hlim := ((F1.mul F2).mul F3).const_mul
    (((d ^ d * (d.factorial * (d - 1) ^ d) : ℕ) : ℝ) / (d : ℝ) ^ (2 * d))
  have hval : ((d ^ d * (d.factorial * (d - 1) ^ d) : ℕ) : ℝ) / (d : ℝ) ^ (2 * d) *
      (1 * (1 / 2) * 1) = twinConst d := by
    unfold twinConst
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, div_pow, pow_mul]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have hpos : (0 : ℝ) < i.val := by exact_mod_cast hi
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [card_twinData]
  have hpow : (i.val : ℝ) ^ (d - 2) * (i.val : ℝ) ^ 2 = (i.val : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  push_cast
  field_simp
  rw [mul_pow]
  rw [show ((i.val : ℕ) : ℝ) ^ (2 * d) =
      (i.val : ℝ) ^ 2 * (i.val : ℝ) ^ d * (i.val : ℝ) ^ (d - 2) by
    rw [← pow_add, ← pow_add]; congr 1; omega]
  ring

end SharpSingularity
