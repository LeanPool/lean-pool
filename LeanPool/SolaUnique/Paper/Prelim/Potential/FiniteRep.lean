/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.FullRepresentative

/-! # Potential: Finite Rep -/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `thm:potential#finite-rep`. The weighted linear estimate for the
positive symmetric truncations yields the local representative, finite and equal to the original
superharmonic function quasi everywhere. -/
theorem thm_potential.finite_rep {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b ⟨ν, Λ, hb⟩ u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let Rep := fun ut : (Fin n → ℝ) → EReal =>
      ∀ (k : ℝ) (hk : 0 < k),
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ))
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) ∧
        (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)
          =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (u x).toReal)
    (∀ (k : ℝ) (hk : 0 < k), ∃ J : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (u x).toReal) J) ∧
    (∀ ζ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ ζ x) →
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ (k : ℝ) (hk : 1 ≤ k) (H J : (Fin n → ℝ) → (Fin n → ℝ)),
          let v := fun x => (min (u x) (k : EReal)).toReal
          MemSobolevLoc Q p (by linarith) v H →
          MemSobolevLoc Q p (by linarith) (fun x => trunc k (zero_lt_one.trans_le hk) (u
              x).toReal) J →
          let A := fun x => ζ x * len (J x) ^ p
          let B := fun x => ζ x * len (H x) ^ p
          let F := fun x => (k - v x) * len (G x) ^ (p - 1) *
            len (fun i => fderiv ℝ ζ x (Pi.single i 1))
          IntegrableOn A (Q : Set (Fin n → ℝ)) ∧ IntegrableOn B (Q : Set (Fin n → ℝ)) ∧
          IntegrableOn F (Q : Set (Fin n → ℝ)) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), A x) ≤ ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ≤ Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ∧
          Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ≤ c * (1 + k)) ∧
    (∃ ut : (Fin n → ℝ) → EReal, Rep ut ∧
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x = ut x ∧ ut x ≠ ⊤ ∧ ut x ≠ ⊥)) ∧
    ∀ ut : (Fin n → ℝ) → EReal, Rep ut →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x = ut x) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨htrunc, henergy, -⟩ := cap_energy Q p hp hpn ν Λ b hb u hu G hG
  exact ⟨htrunc, henergy, full_representative Q p hp hpn b ⟨ν, Λ, hb⟩ u hu⟩

end PLaplace.Paper
