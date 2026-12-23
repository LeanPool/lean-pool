/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Radilem.Parameters
public import LeanPool.SolaUnique.Paper.Flux.Radilem.Step2

/-! # Radilem: Step3 -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

private theorem density_factor {R d p n γ ϰ : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (hp : 0 < p - 1) (hϰ : ϰ = n - p + (p - 1) * γ) :
    (d / R ^ (n - p)) ^ (1 / (p - 1)) = R ^ γ * (R ^ (-ϰ) * d) ^ (1 / (p - 1)) := by
  have he : ϰ - (n - p) = (p - 1) * γ := by rw [hϰ]; ring
  have he' : (ϰ - (n - p)) * (1 / (p - 1)) = γ := by
    rw [he]
    field_simp
  have hf : R ^ (ϰ - (n - p)) * (R ^ (-ϰ) * d) = d / R ^ (n - p) := by
    rw [← mul_assoc, ← Real.rpow_add hR]
    rw [show ϰ - (n - p) + -ϰ = -(n - p) by ring, Real.rpow_neg hR.le]
    exact inv_mul_eq_div _ _
  rw [← hf, Real.mul_rpow (Real.rpow_nonneg hR.le _)
    (mul_nonneg (Real.rpow_nonneg hR.le _) hd), ← Real.rpow_mul hR.le, he']

private theorem normalized_iteration (Φ M f : ℕ → ℝ) (t a c : ℝ)
    (ht : 0 < t) (ha : a ≤ t / 2) (hc : 0 ≤ c)
    (hf : ∀ j, 0 < f j) (hfs : ∀ j, f (j + 1) = t * f j)
    (hΦ : ∀ j, 0 ≤ Φ j) (hM : ∀ j, 0 ≤ M j)
    (hdec : ∀ j, Φ (j + 1) ≤ a * Φ j + c * M j)
    (k : ℕ) (hrecord : ∀ j ≤ k, M j ≤ f j / f k * M k) :
    ∀ j ≤ k, Φ j / f j ≤ Φ 0 / f 0 + 2 * (c / t * (M k / f k)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (mul_nonneg (div_nonneg hc ht.le) (div_nonneg (hM k) (hf k).le)))
  | succ j ih =>
    intro hj
    have hnext : Φ (j + 1) / f (j + 1) ≤ 1 / 2 * (Φ j / f j) + c / t * (M k / f k) := by
      calc
        _ ≤ (a * Φ j + c * M j) / f (j + 1) :=
          div_le_div_of_nonneg_right (hdec j) (hf _).le
        _ ≤ (t / 2 * Φ j + c * (f j / f k * M k)) / (t * f j) := by
          rw [hfs]
          exact div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_right ha (hΦ j))
              (mul_le_mul_of_nonneg_left (hrecord j (Nat.le_of_succ_le hj)) hc))
            (mul_pos ht (hf j)).le
        _ = _ := by field_simp [(hf j).ne', (hf k).ne', ht.ne']
    have hj' := ih (Nat.le_of_succ_le hj)
    linarith only [hnext, hj', div_nonneg (hΦ 0) (hf 0).le]

private theorem denormalize_predecessor {x y m fj f0 fk t c : ℝ}
    (hfj : 0 < fj) (hf0 : 0 < f0) (ht : 0 < t) (hfk : fk = t * fj)
    (h : x / fj ≤ y / f0 + 2 * (c / t * (m / fk))) :
    x ≤ fj / f0 * y + (2 * c / t / t) * m := by
  calc
    x ≤ (y / f0 + 2 * (c / t * (m / fk))) * fj := (div_le_iff₀ hfj).1 h
    _ = _ := by rw [hfk]; field_simp

/-- `radilem#step3`: for each limit and every record, the earlier
densities are bounded by the record density with the factor `(R_l/r)^γ`. Iterated excess
decay controls the predecessor excess, and the initial-scale contribution is absorbed
for all sufficiently small records for each fixed limit. -/
theorem radilem.step3 (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ (γ ϰ θ : ℝ) (hϰ : (n : ℝ) - p < ϰ) (hθ : 0 < θ) (hθ' : θ < 1 / 4)
      (c₃ : ℝ) (c₂ : ℝ → ℝ),
      0 < γ ∧ ϰ = (n : ℝ) - p + (p - 1) * γ ∧ 1 ≤ c₃ ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 < c₂ s) ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
        (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
      ∀ m : Radon.LocalSigned Q,
        (∀ (i : Fin I) (φ : C_c(Q, ℝ)),
          Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
            atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) →
      ∀ (hm₀ : m.neg = 0) (x₀ : Q) (R₀ : ℝ) (hR₀ : 0 < R₀)
        (hadm : {x | len (x - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ))),
        (let _ := m.pos_lf
         wolffPotential Q p hp hpn m.pos x₀ R₀ hR₀
           (fun y hy => hadm
             ((show len (y - (x₀ : Fin n → ℝ)) < R₀ from hy).le.trans (by linarith))) = ⊤) →
        let R : ℕ → ℝ := fun k => θ ^ k * R₀
        let a : ℕ → ℝ := fun k => (R k) ^ (-ϰ) *
          (m.pos.real (Radon.closedBallIn Q x₀ (R k)) - m.neg.real (Radon.closedBallIn Q x₀ (R k)))
        let records : Set ℕ :=
          {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
        records.Infinite ∧ Tendsto a (atTop ⊓ 𝓟 records) atTop ∧
        ∃ (hR : ∀ k, 0 < R k)
          (hRQ : ∀ k, {x | len (x - (x₀ : Fin n → ℝ)) ≤ R k} ⊆ (Q : Set (Fin n → ℝ))),
          let M := fun k => fluxDensity Q p hp hpn m hm₀ x₀ (R k) (hR k) (hRQ k)
          (∀ k ∈ records, ∀ l ≤ k, M l ≤ (R l / R k) ^ γ * M k) ∧
          ∀ (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ)),
            IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv →
            ∃ hvint : ∀ k, IntegrableOn v (euclidBall (x₀ : Fin n → ℝ) (R k) : Set (Fin n → ℝ)),
              let Φ := fun k => fluxExcess Q v x₀ (R k) (hR k) (hRQ k) (hvint k)
              (∀ k ∈ records, Φ (k - 1) ≤ (R k / (θ * R₀)) ^ γ * Φ 0 + c₃ * M k) ∧
              (∀ᶠ k in atTop, k ∈ records → Φ (k - 1) ≤ (1 + c₃) * M k) ∧
              ∀ (k : ℕ) (s : ℝ), 1 ≤ s → s < sStar n p hp hpn →
                IntegrableOn (fun x => len (Dv x) ^ s)
                  (euclidBall (x₀ : Fin n → ℝ) (R k / 2) : Set (Fin n → ℝ)) ∧
                R k * (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (R k / 2) : Set (Fin n → ℝ)),
                    len (Dv x) ^ s) ^ (1 / s) ≤ c₂ s * (Φ k + M k) := by
  obtain ⟨c₁, β, cσ, c₂, γ, ϰ, θ, -, -, -, hcσ, hc₂, -, hγ, hϰeq, hϰ, hθ, hθ', hθsmall,
    hdecay⟩ := radilem.parameters n p hp hpn ν Λ
  have hα : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (by linarith)
  let t := θ ^ γ
  have ht : 0 < t := Real.rpow_pos_of_pos hθ γ
  have hcσθ := hcσ θ hθ hθ'.le
  let c₃ := max 1 (2 * cσ θ / t / t)
  have hc₃ := le_max_right (1 : ℝ) (2 * cσ θ / t / t)
  have hcoef : c₁ * θ ^ β ≤ t / 2 := by
    rw [show β = (β - γ) + γ by ring, Real.rpow_add hθ, ← mul_assoc, show t / 2 = 1 / 2 * t by ring]
    exact mul_le_mul_of_nonneg_right hθsmall ht.le
  refine ⟨γ, ϰ, θ, hϰ, hθ, hθ', c₃, c₂, hγ, hϰeq, le_max_left _ _, hc₂, ?_⟩
  intro Q b hb I hI mSeq vSeq hL hnonneg m hm hm₀ x₀ R₀ hR₀ hadm hW
  let R : ℕ → ℝ := fun k => θ ^ k * R₀
  let mass : ℝ → ℝ := fun r =>
    m.pos.real (Radon.closedBallIn Q x₀ r) - m.neg.real (Radon.closedBallIn Q x₀ r)
  let a : ℕ → ℝ := fun k => (R k) ^ (-ϰ) * mass (R k)
  let records : Set ℕ := {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
  obtain ⟨-, hinf, -, hlim⟩ :=
    radilem.step2 p hp hpn Q m hm₀ x₀ R₀ hR₀ hadm γ ϰ θ hγ hϰ hϰeq hθ hθ' hW
  have hR (k : ℕ) : 0 < R k := mul_pos (pow_pos hθ _) hR₀
  have hRle (k : ℕ) : R k ≤ R₀ :=
    mul_le_of_le_one_left hR₀.le (pow_le_one₀ hθ.le (by linarith))
  have hRQ (k : ℕ) : {x | len (x - (x₀ : Fin n → ℝ)) ≤ R k} ⊆ (Q : Set (Fin n → ℝ)) :=
    fun _ hx => hadm (hx.trans ((hRle k).trans (by linarith)))
  have hRzero : R 0 = R₀ := by simp only [R, pow_zero, one_mul]
  have hRs (k : ℕ) : R (k + 1) = θ * R k := by dsimp [R]; rw [pow_succ]; ring
  let M (k : ℕ) := fluxDensity Q p hp hpn m hm₀ x₀ (R k) (hR k) (hRQ k)
  let f (k : ℕ) := (R k) ^ γ
  have hf (k : ℕ) : 0 < f k := Real.rpow_pos_of_pos (hR k) γ
  have hfs (k : ℕ) : f (k + 1) = t * f k := by
    simp only [f, hRs, Real.mul_rpow hθ.le (hR k).le, t]
  have hmass (r : ℝ) : 0 ≤ mass r := by
    simp only [mass, hm₀, measureReal_zero, Pi.zero_apply, sub_zero, measureReal_nonneg]
  have hM (k : ℕ) : 0 ≤ M k :=
    Real.rpow_nonneg (div_nonneg (hmass _) (Real.rpow_nonneg (hR k).le _)) _
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (Real.rpow_nonneg (hR k).le _) (hmass _)
  have hfactor (k : ℕ) : M k = f k * a k ^ (1 / (p - 1)) :=
    density_factor (hR k) (hmass _) (by linarith) hϰeq
  have hrat (l k : ℕ) : (R l / R k) ^ γ = f l / f k :=
    Real.div_rpow (hR l).le (hR k).le γ
  have hrecord (k : ℕ) (hk : k ∈ records) (l : ℕ) (hl : l ≤ k) :
      M l ≤ (R l / R k) ^ γ * M k := by
    have hal : a l ≤ a k := (lt_or_eq_of_le hl).elim (fun h => (hk.2 l h).le)
      (fun h => le_of_eq (congrArg a h))
    rw [hrat, hfactor l, hfactor k, div_mul_eq_mul_div, mul_comm (f k),
      mul_div_assoc, mul_div_cancel_right₀ _ (hf k).ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha l) hal hα) (hf l).le
  refine ⟨hinf, hlim, hR, hRQ, hrecord, ?_⟩
  intro i v Dv hv
  have hdec k :=
    hdecay Q b hb I hI mSeq vSeq hL hnonneg m hm i v Dv hv x₀ (R k) (hR k) (hRQ k)
  have hvint (k : ℕ) : IntegrableOn v (euclidBall (x₀ : Fin n → ℝ) (R k) : Set (Fin n → ℝ)) := by
    obtain ⟨-, hint, -⟩ := hdec k
    exact hint _ (hR k) le_rfl
  let Φ (k : ℕ) := fluxExcess Q v x₀ (R k) (hR k) (hRQ k) (hvint k)
  have hΦ (k : ℕ) : 0 ≤ Φ k := average_nonneg fun x => abs_nonneg _
  have hdecayGrid (k : ℕ) : Φ (k + 1) ≤ c₁ * θ ^ β * Φ k + cσ θ * M k := by
    obtain ⟨hm₀', hvint', hdec₁, -⟩ := hdec k
    simp only [Φ, fluxExcess, hRs]
    exact hdec₁ θ hθ hθ'.le
  have hgrad (k : ℕ) (s : ℝ) (hs : 1 ≤ s) (hs' : s < sStar n p hp hpn) :
      IntegrableOn (fun x => len (Dv x) ^ s)
        (euclidBall (x₀ : Fin n → ℝ) (R k / 2) : Set (Fin n → ℝ)) ∧
      R k * (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (R k / 2) : Set (Fin n → ℝ)),
          len (Dv x) ^ s) ^ (1 / s) ≤ c₂ s * (Φ k + M k) := by
    obtain ⟨hm₀', hvint', hbnd⟩ := hdec k
    exact hbnd.2 s hs hs'
  have hprev (k : ℕ) (hk : k ∈ records) : R k = θ * R (k - 1) := by
    have hs : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
    rw [← hRs, hs]
  have hΦrec (k : ℕ) (hk : k ∈ records) :
      Φ (k - 1) ≤ (R k / (θ * R₀)) ^ γ * Φ 0 + c₃ * M k := by
    have hrec (l : ℕ) (hl : l ≤ k) := hrat l k ▸ hrecord k hk l hl
    have hiter := normalized_iteration Φ M f t (c₁ * θ ^ β) (cσ θ)
      ht hcoef hcσθ.le hf hfs hΦ hM hdecayGrid k hrec (k - 1) (Nat.sub_le _ _)
    have hfk : f k = t * f (k - 1) := by
      have hs : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      rw [← hfs, hs]
    have hnorm := denormalize_predecessor (hf (k - 1)) (hf 0) ht hfk hiter
    have hratio : R (k - 1) / R 0 = R k / (θ * R₀) := by
      rw [hRzero, hprev k hk]
      field_simp
    rw [← hrat, hratio] at hnorm
    exact hnorm.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc₃ (hM k)) _)
  refine ⟨hvint, hΦrec, ?_, hgrad⟩
  let A := Φ 0 / (θ * R₀) ^ γ
  have hA : 0 ≤ A := div_nonneg (hΦ 0) (Real.rpow_nonneg (mul_pos hθ hR₀).le _)
  have hlim' : Tendsto a (atTop ⊓ 𝓟 records) atTop := hlim
  have hevent : ∀ᶠ k in atTop ⊓ 𝓟 records, A ^ (p - 1) ≤ a k :=
    (tendsto_atTop.1 hlim') _
  rw [eventually_inf_principal] at hevent
  filter_upwards [hevent] with k hkbound hk
  have hsmall : A ≤ a k ^ (1 / (p - 1)) := by
    simpa only [one_div, Real.rpow_rpow_inv hA (by linarith : p - 1 ≠ 0)] using
      Real.rpow_le_rpow (Real.rpow_nonneg hA _) (hkbound hk) hα
  have hinitial : (R k / (θ * R₀)) ^ γ * Φ 0 ≤ M k := by
    rw [hfactor, Real.div_rpow (hR k).le (mul_pos hθ hR₀).le]
    calc
      _ = f k * A := by dsimp [f, A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (hf k).le
  calc
    _ ≤ (R k / (θ * R₀)) ^ γ * Φ 0 + c₃ * M k := hΦrec k hk
    _ ≤ M k + c₃ * M k := add_le_add_left hinitial _
    _ = (1 + c₃) * M k := by ring

end PLaplace.Paper

end
