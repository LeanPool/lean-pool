/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Defs

/-! # Exceptional grid events in the covering estimate -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

variable {Ω ρ : Type} [Fintype Ω]

namespace Asm

open Classical in
/-- The numerical fail75 used in the asm estimate. -/
def fail75 (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (balanced : ℕ → ℤ → Prop) (α γ ω : ℝ)
    (r0 B c Jmax Imax : ℕ) {q p : ℕ} (ζ : Grid Jmax Imax q p) (f : Ω) : ℝ :=
  (((range Imax).filter (fun i => good σ P S balanced α γ r0 i f ∧
      SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f)).card : ℝ) +
    (((range Imax).filter (fun i => hasBalanced S balanced B i f ∧
      RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f)).card : ℝ)

open Classical in
/--
The filtered set `(((range Imax).filter (fun i => balanced i (scell S i f) ∧ χ < Dij σ x y S
(θW ζ) (θZ ζ) B r i j f)).card : ℝ)` used by `Asm`.
-/
def Dcnt (σ : Ω → ℝ) (x y S : Ω → ℝ) (balanced : ℕ → ℤ → Prop) (χ : ℝ) (B r Jmax Imax : ℕ)
    {q p : ℕ} (ζ : Grid Jmax Imax q p) (j : ℕ) (f : Ω) : ℝ :=
  (((range Imax).filter (fun i => balanced i (scell S i f) ∧
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f)).card : ℝ)

open Classical in
theorem pG_nonneg (Jmax Imax q p : ℕ) : 0 ≤ pG Jmax Imax q p := by
  unfold pG; positivity

open Classical in
theorem Dij_nonneg {σ : Ω → ℝ} (hσ : ∀ f, 0 ≤ σ f) (x y S : Ω → ℝ) (θW θZ : ℕ → ℝ)
    (B r i j : ℕ) (f : Ω) : 0 ≤ Dij σ x y S θW θZ B r i j f := by
  unfold Dij
  refine add_nonneg (MutualInfo.klCond_nonneg hσ _ _ _ _) ?_
  unfold MutualInfo.condExp
  refine div_nonneg (Finset.sum_nonneg fun f' _ => ?_) (MutualInfo.cell_nonneg hσ _ _)
  split_ifs with h1
  · refine mul_nonneg (hσ f') ?_
    dsimp only
    split_ifs with h2
    · exact MutualInfo.klCond_nonneg hσ _ _ _ _
    · exact le_refl 0
  · exact le_refl 0

open Classical in
theorem fail75_nonneg (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (balanced : ℕ → ℤ → Prop)
    (α γ ω : ℝ) (r0 B c Jmax Imax : ℕ) {q p : ℕ} (ζ : Grid Jmax Imax q p) (f : Ω) :
    0 ≤ fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f := by
  unfold fail75; positivity

open Classical in
theorem Dcnt_nonneg (σ : Ω → ℝ) (x y S : Ω → ℝ) (balanced : ℕ → ℤ → Prop) (χ : ℝ)
    (B r Jmax Imax : ℕ) {q p : ℕ} (ζ : Grid Jmax Imax q p) (j : ℕ) (f : Ω) :
    0 ≤ Dcnt σ x y S balanced χ B r Jmax Imax ζ j f := by
  unfold Dcnt; positivity

open Classical in
theorem card_lt_le {ι : Type*} (s : Finset ι) (Q : ι → Prop) (D : ι → ℝ)
    (hD : ∀ i ∈ s, 0 ≤ D i) {t : ℝ} (ht : 0 < t) :
    ((s.filter (fun i => Q i ∧ t < D i)).card : ℝ) ≤ (∑ i ∈ s, if Q i then D i else 0) / t := by
  rw [le_div_iff₀ ht, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : Q i ∧ t < D i
  · rw [ite_eq_left h, ite_eq_left h.1]; push_cast; linarith [h.2]
  · rw [ite_eq_right h]; push_cast
    split_ifs with hq
    · have := hD i hi; linarith
    · linarith

open Classical in
theorem rearr {κ : Type*} (sj si : Finset ℕ) (Z : Finset κ) (w : κ → ℝ) (A M : ℕ → Prop)
    (D : κ → ℕ → ℕ → ℝ) (χ : ℝ) :
    ∑ j ∈ sj, (if A j then ∑ ζ ∈ Z, w ζ * ((∑ i ∈ si, if M i then D ζ i j else 0) / χ) else 0) =
      ∑ ζ ∈ Z, w ζ * ((∑ i ∈ si, ∑ j ∈ sj, if M i ∧ A j then D ζ i j else 0) / χ) := by
  calc ∑ j ∈ sj, (if A j then ∑ ζ ∈ Z, w ζ * ((∑ i ∈ si, if M i then D ζ i j else 0) / χ)
          else 0)
        = ∑ j ∈ sj, ∑ ζ ∈ Z, (if A j then w ζ * ((∑ i ∈ si, if M i then D ζ i j else 0) / χ)
            else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ ζ ∈ Z, ∑ j ∈ sj, (if A j then w ζ * ((∑ i ∈ si, if M i then D ζ i j else 0) / χ)
            else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [Finset.sum_comm (s := si), Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hA : A j
          · rw [ite_eq_left hA]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hM : M i
            · rw [ite_eq_left hM, ite_eq_left ⟨hM, hA⟩]
            · rw [ite_eq_right hM, ite_eq_right (fun h => hM h.1)]
          · rw [ite_eq_right hA]
            have : ∑ i ∈ si, (if M i ∧ A j then D ζ i j else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hA h.2)
            rw [this, zero_div, mul_zero]

open Classical in
theorem massE_le {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {balanced : ℕ → ℤ → Prop} {K : ℕ}
    (hσ : ∀ f, 0 ≤ σ f) {α γ ω η : ℝ} (hη : 0 < η) (hK : 0 < (K : ℝ))
    (r0 B c Jmax Imax q p : ℕ) (hpG : ∑ _ζ : Grid Jmax Imax q p, pG Jmax Imax q p = 1)
    (h75i : ∀ θZ : ℕ → ℝ, ∑ f, σ f * (((range Imax).filter
        (fun i => good σ P S balanced α γ r0 i f ∧
      SepFail σ P x y S θZ B r0 Jmax i α ω f)).card : ℝ) ≤ 2 ^ (r0 + 1) * K * (ω / α))
    (h75ii : ∀ θZ : ℕ → ℝ, ∑ f, σ f * (((range Imax).filter (fun i => hasBalanced S balanced B i f ∧
      RatFail σ P x y S θZ B c Jmax (kOf S balanced B i f) i f)).card : ℝ) ≤ 27 * K / (B : ℝ) ^ 7) :
    Covariance.mass σ {f | η * K / 16 < ∑ ζ : Grid Jmax Imax q p,
        pG Jmax Imax q p * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f} ≤
      16 * (2 ^ (r0 + 1) * (ω / α) + 27 / (B : ℝ) ^ 7) / η := by
  have ht : 0 < η * (K : ℝ) / 16 := by positivity
  set t := η * (K : ℝ) / 16 with htdef
  set Eg : Ω → ℝ := fun f => ∑ ζ : Grid Jmax Imax q p,
    pG Jmax Imax q p * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f with hEg
  have hEg0 : ∀ f, 0 ≤ Eg f := fun f => Finset.sum_nonneg fun ζ _ =>
    mul_nonneg (pG_nonneg _ _ _ _) (fail75_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ ζ f)
  set bound := 2 ^ (r0 + 1) * (K : ℝ) * (ω / α) + 27 * K / (B : ℝ) ^ 7 with hbound
  have h1 : Covariance.mass σ {f | t < Eg f} ≤ ∑ f, σ f * Eg f / t := by
    unfold Covariance.mass
    refine Finset.sum_le_sum fun f _ => ?_
    rw [Set.indicator_apply]
    split_ifs with h
    · have h' : t < Eg f := h
      rw [le_div_iff₀ ht]
      nlinarith [hσ f]
    · exact div_nonneg (mul_nonneg (hσ f) (hEg0 f)) ht.le
  have h2 : ∑ f, σ f * Eg f = ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
      ∑ f, σ f * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f := by
    simp only [hEg, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun f _ => by ring
  have h3 : ∀ ζ : Grid Jmax Imax q p,
      ∑ f, σ f * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f ≤ bound := by
    intro ζ
    have e : ∑ f, σ f * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f =
        (∑ f, σ f * (((range Imax).filter (fun i => good σ P S balanced α γ r0 i f ∧
          SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f)).card : ℝ)) +
        ∑ f, σ f * (((range Imax).filter (fun i => hasBalanced S balanced B i f ∧
          RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f)).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by unfold fail75; ring
    rw [e, hbound]
    exact add_le_add (h75i (θZ ζ)) (h75ii (θZ ζ))
  have h4 : ∑ f, σ f * Eg f ≤ bound := by
    rw [h2]
    calc ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          ∑ f, σ f * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f
        ≤ ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * bound :=
          Finset.sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left (h3 ζ) (pG_nonneg _ _ _ _)
      _ = bound := by rw [← Finset.sum_mul, hpG, one_mul]
  have h5 : ∑ f, σ f * Eg f / t = (∑ f, σ f * Eg f) / t := by rw [Finset.sum_div]
  have hbk : bound = (K : ℝ) * (2 ^ (r0 + 1) * (ω / α) + 27 / (B : ℝ) ^ 7) := by
    rw [hbound]; ring
  calc Covariance.mass σ {f | t < Eg f} ≤ (∑ f, σ f * Eg f) / t := h1.trans h5.le
    _ ≤ bound / t := div_le_div_of_nonneg_right h4 ht.le
    _ = 16 * (2 ^ (r0 + 1) * (ω / α) + 27 / (B : ℝ) ^ 7) / η := by
      rw [hbk, htdef]
      field_simp

open Classical in
theorem sumX_le {σ : Ω → ℝ} {x y S : Ω → ℝ} {balanced : ℕ → ℤ → Prop} {K : ℕ}
    (hσ : ∀ f, 0 ≤ σ f) {Λ χ η : ℝ} (hΛ : 0 ≤ Λ) (hχ : 0 < χ) (hη : 0 < η) (hK : 1 ≤ (K : ℝ))
    (B r Jmax Imax q p : ℕ) (hpG : ∑ _ζ : Grid Jmax Imax q p, pG Jmax Imax q p = 1)
    (h33 : ∀ θW θZ : ℕ → ℝ, ∑ f, σ f * ∑ i ∈ range Imax, ∑ j ∈ range Jmax,
      (if balanced i (scell S i f) ∧ Admissible σ x Λ K j f then Dij σ x y S θW θZ B r i j f
        else 0) ≤ ((B + r : ℕ) : ℝ) * (r * (Λ * K) + 2 ^ (r + 1) / Real.log 2 + r * K)) :
    ∑ f, σ f * (((range Jmax).filter (fun j => Admissible σ x Λ K j f ∧
        η * K / 16 < ∑ ζ : Grid Jmax Imax q p,
          pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f)).card : ℝ) ≤
      16 * ((((B + r : ℕ) : ℝ) * (r * Λ + 2 ^ (r + 1) / Real.log 2 + r)) / (χ * η)) := by
  have hK0 : (0 : ℝ) < K := by linarith
  have ht : 0 < η * (K : ℝ) / 16 := by positivity
  set t := η * (K : ℝ) / 16 with htdef
  set Bnd := ((B + r : ℕ) : ℝ) * (r * (Λ * K) + 2 ^ (r + 1) / Real.log 2 + r * K) with hBnd
  set X : Grid Jmax Imax q p → Ω → ℝ := fun ζ f => ∑ i ∈ range Imax, ∑ j ∈ range Jmax,
    if balanced i (scell S i f) ∧ Admissible σ x Λ K j f
    then Dij σ x y S (θW ζ) (θZ ζ) B r i j f else 0 with hXdef
  set T : Ω → ℝ := fun f => ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * (X ζ f / χ) with hT
  have hD : ∀ (ζ : Grid Jmax Imax q p) j f, Dcnt σ x y S balanced χ B r Jmax Imax ζ j f ≤
      (∑ i ∈ range Imax, if balanced i (scell S i f) then Dij σ x y S (θW ζ) (θZ ζ) B r i j f
        else 0) / χ := fun ζ j f =>
    card_lt_le (range Imax) (fun i => balanced i (scell S i f))
      (fun i => Dij σ x y S (θW ζ) (θZ ζ) B r i j f)
      (fun i _ => Dij_nonneg hσ x y S _ _ B r i j f) hχ
  have hXf : ∀ f, (((range Jmax).filter (fun j => Admissible σ x Λ K j f ∧
      t < ∑ ζ : Grid Jmax Imax q p,
        pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f)).card : ℝ) ≤ T f / t := by
    intro f
    refine (card_lt_le (range Jmax) (fun j => Admissible σ x Λ K j f)
      (fun j => ∑ ζ : Grid Jmax Imax q p,
        pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f)
      (fun j _ => Finset.sum_nonneg fun ζ _ =>
        mul_le_mul_of_nonneg_left (Dcnt_nonneg _ _ _ _ _ _ _ _ _ _ ζ j f)
          (pG_nonneg _ _ _ _) |>.trans_eq' (by ring)) ht).trans ?_
    refine div_le_div_of_nonneg_right ?_ ht.le
    have hre := rearr (range Jmax) (range Imax) (univ : Finset (Grid Jmax Imax q p))
      (fun _ => pG Jmax Imax q p)
      (fun j => Admissible σ x Λ K j f) (fun i => balanced i (scell S i f))
      (fun (ζ : Grid Jmax Imax q p) i j => Dij σ x y S (θW ζ) (θZ ζ) B r i j f) χ
    have hTf : T f = ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        ((∑ i ∈ range Imax, ∑ j ∈ range Jmax, if balanced i (scell S i f) ∧ Admissible σ x Λ K j f
          then Dij σ x y S (θW ζ) (θZ ζ) B r i j f else 0) / χ) := rfl
    rw [hTf, ← hre]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact Finset.sum_le_sum fun ζ _ =>
        mul_le_mul_of_nonneg_left (hD ζ j f) (pG_nonneg _ _ _ _)
    · exact le_refl 0
  have hsum : ∑ f, σ f * T f ≤ Bnd / χ := by
    have e : ∑ f, σ f * T f = ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        ((∑ f, σ f * X ζ f) / χ) := by
      calc ∑ f, σ f * T f
          = ∑ f, ∑ ζ : Grid Jmax Imax q p, σ f * (pG Jmax Imax q p * (X ζ f / χ)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hT, Finset.mul_sum]
        _ = ∑ ζ : Grid Jmax Imax q p, ∑ f, σ f * (pG Jmax Imax q p * (X ζ f / χ)) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun ζ _ => ?_
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            ring
    rw [e]
    calc ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * ((∑ f, σ f * X ζ f) / χ)
        ≤ ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * (Bnd / χ) :=
          Finset.sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (h33 (θW ζ) (θZ ζ)) hχ.le) (pG_nonneg _ _ _ _)
      _ = Bnd / χ := by rw [← Finset.sum_mul, hpG, one_mul]
  have h1 : ∑ f, σ f * (((range Jmax).filter (fun j => Admissible σ x Λ K j f ∧
      t < ∑ ζ : Grid Jmax Imax q p,
        pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f)).card : ℝ) ≤
      (∑ f, σ f * T f) / t := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hXf f) (hσ f)
  have hlog : 0 ≤ (2 : ℝ) ^ (r + 1) / Real.log 2 :=
    div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hBr : (0 : ℝ) ≤ ((B + r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBnd : Bnd ≤ (K : ℝ) * (((B + r : ℕ) : ℝ) * (r * Λ + 2 ^ (r + 1) / Real.log 2 + r)) := by
    rw [hBnd]
    have : (2 : ℝ) ^ (r + 1) / Real.log 2 ≤ K * (2 ^ (r + 1) / Real.log 2) := by nlinarith
    nlinarith
  calc _ ≤ (∑ f, σ f * T f) / t := h1
    _ ≤ (Bnd / χ) / t := div_le_div_of_nonneg_right hsum ht.le
    _ ≤ ((K : ℝ) * (((B + r : ℕ) : ℝ) * (r * Λ + 2 ^ (r + 1) / Real.log 2 + r)) / χ) / t := by
      apply div_le_div_of_nonneg_right _ ht.le
      exact div_le_div_of_nonneg_right hBnd hχ.le
    _ = 16 * ((((B + r : ℕ) : ℝ) * (r * Λ + 2 ^ (r + 1) / Real.log 2 + r)) / (χ * η)) := by
      rw [htdef]
      field_simp

end Asm

end Prop71
end Halving
