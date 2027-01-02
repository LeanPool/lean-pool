/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Signature

/-!
# Persistence of positivity under specialization
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable {F G : Form} {B : Lift n m f g} (K : ProductData B h F G)

/-- The scalar in the homogeneous division is a positive common factor near zero. -/
theorem evaluation {t : ℝ} (ht : 0 < K.scale t) (hm : m = n - 1 + (n - 1))
    (z : CPoint) (hz : SimpleAt (deformation f F t) (deformation g G t) z)
    (hp : p.IsHomogeneous m) :
    atC z (B.give (K.reduce t (p * p))) =
    K.scale t • (atC z p / atC z h ^ (n - 1)) ^ 2 := by
  have act (r : Form) (hr : r.IsHomogeneous (m + m)) :
      (K.scale t : ℂ) * atC z r = atC z h ^ m * atC z (B.give (K.reduce t r)) := by
    obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp (K.relation t r hr)
    have H := congrArg (atC z) he
    rw [map_add, map_mul, map_mul, hz.1, hz.2.1, mul_zero, mul_zero, zero_add,
      map_sub, map_smul, map_mul, map_pow, Complex.real_smul] at H
    exact sub_eq_zero.mp H.symm
  have hn : atC z h ^ m ≠ 0 := by
    have H := act (X 2 ^ (m + m)) (isHomogeneous_X_pow _ _)
    have hu : atC z (X 2 ^ (m + m)) = 1 := by simp [atC, pt]
    intro hx
    rw [hu, mul_one, hx, zero_mul] at H
    exact ht.ne' (Complex.ofReal_eq_zero.mp H)
  rw [Complex.real_smul, div_pow, ← pow_mul, show (n - 1) * 2 = m by omega, ← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  rw [mul_comm _ (atC z h ^ m), ← act (p * p) (hp.mul hp), map_mul, sq]

/-- The square of a lifted class reduced first by the product rule and then in the moving
quotient. -/
def squareAt (R : Motion n m f g F G) (t : ℝ) (x : SpaceA n) :=
  R.reduce t (B.give (K.reduce t (B.give x * B.give x)))

theorem variable_family {T : Type} [TopologicalSpace T] {u : T → Form}
    (hu : Family u) {τ : T → ℝ} (hc : Continuous τ) :
    Continuous (fun x => K.reduce (τ x) (u x)) := by
  induction hu with
  | fixed q => exact (K.continuous _).comp hc
  | add _ _ u v => simp only [map_add]; exact u.add v
  | scale c hc _ u => simp only [← smul_eq_C_mul, map_smul];exact hc.smul u

theorem persist (R : Motion n m f g F G) (hR : B.red = R.reduce 0)
    (L : Dual ℝ (SpaceA n)) (E : (Fin k → ℝ) →ₗ[ℝ] SpaceA n)
    (hp : ∀ x, x ≠ 0 → 0 < form K L (E x) (E x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, x ≠ 0 → 0 < L (squareAt K R t (E x)) := by
  apply stable_positive 0 (fun t x => L (squareAt K R t (E x)))
  · have hs : Family (fun z : ℝ × (Fin k → ℝ) => B.give (E z.2)) :=
      (linear_family (B.give.comp E)).compose continuous_snd
    exact L.continuous_of_finiteDimensional.comp
      (R.continuous_family ((linear_family B.give).compose
        (variable_family K (hs.mul hs) continuous_fst)) continuous_fst)
  · intro t c x
    simp [squareAt, smul_smul, pow_two]
  · intro x hx
    rw [squareAt, ← hR, B.section_eq]
    exact hp x hx

theorem eval_square (R : Motion n m f g F G) {t : ℝ} (ht : 0 < K.scale t)
    (hm : m = n - 1 + (n - 1)) (S : Simple n (deformation f F t) (deformation g G t))
    (e : SpaceA n ≃ₗ[ℝ] S.Output)
    (he : ∀ q : Form, q.IsHomogeneous m → e (R.reduce t q) = S.values q) :
    ∃ (u : Fin S.nr → SpaceA n →ₗ[ℝ] ℝ) (v : Fin S.nc → SpaceA n →ₗ[ℝ] ℂ),
      ∀ x, e (squareAt K R t x) =
        K.scale t • ((fun i => (u i x) ^ 2), fun j => (v j x) ^ 2) := by
  let H := S.values.comp B.give
  let u (i : Fin S.nr) := (onChart h (S.real i) ^ (n - 1))⁻¹ •
    ((LinearMap.proj i).comp ((LinearMap.fst ℝ (Fin S.nr → ℝ) (Fin S.nc → ℂ)).comp H))
  let v (j : Fin S.nc) := (atC (S.pair j) h ^ (n - 1))⁻¹ •
    ((LinearMap.proj j).comp ((LinearMap.snd ℝ (Fin S.nr → ℝ) (Fin S.nc → ℂ)).comp H))
  refine ⟨u, v, fun x => ?_⟩
  rw [squareAt, he _ (B.degree _), S.values_apply]
  apply Prod.ext
  · funext i
    have hu : u i x = onChart (B.give x) (S.real i) / onChart h (S.real i) ^ (n - 1) := by
      change _⁻¹ * (S.values (B.give x)).1 i = _
      rw [S.values_apply, div_eq_inv_mul]
    change onChart _ _ = K.scale t * (u i x) ^ 2
    rw [hu]
    apply Complex.ofReal_injective
    have hh := evaluation K ht hm (realPoint (S.real i)) (S.simple (.inl i)) (B.degree x)
    simpa only [atC_real, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div] using hh
  · funext j
    have hv : v j x = atC (S.pair j) (B.give x) / atC (S.pair j) h ^ (n - 1) := by
      change _⁻¹ * (S.values (B.give x)).2 j = _
      rw [S.values_apply, div_eq_inv_mul]
    change atC _ _ = K.scale t • (v j x) ^ 2
    rw [hv]
    exact evaluation K ht hm (S.pair j) (S.at_pair j) (B.degree x)

end ForgetDB.Harmonics.Signed.Gichev.ELK
