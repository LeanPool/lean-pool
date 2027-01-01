/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Process

/-! # Uniform choices of shifts and scales -/

@[expose] public section

noncomputable section

open Finset

namespace Halving.Choices

open scoped Classical in
/-- The shift type represented by `Fin (2 ^ J) × Fin (2 ^ J)`. -/
abbrev Shift (J : ℕ) := Fin (2 ^ J) × Fin (2 ^ J)

open scoped Classical in
/-- The draw functions of type `(Fin L → Fin R) × (Fin L → Shift J)`. -/
abbrev Draw (L R J : ℕ) := (Fin L → Fin R) × (Fin L → Shift J)

open scoped Classical in
/-- The uniform given by `(((2 : ℝ) ^ J) ^ 2)⁻¹`. -/
def uniform {J : ℕ} (_ : Shift J) : ℝ := (((2 : ℝ) ^ J) ^ 2)⁻¹

open scoped Classical in
/-- The wθ given by `(∏ j, Rectangles.prD δK R (ω.1 j)) * ∏ j, uniform (ω.2 j)`. -/
def wθ (L : ℕ) (δK : ℝ) {R J : ℕ} (ω : Draw L R J) : ℝ :=
  (∏ j, Rectangles.prD δK R (ω.1 j)) * ∏ j, uniform (ω.2 j)

open scoped Classical in
/-- The scl given by `ω ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩`. -/
def scl (L : ℕ) [NeZero L] {X : Type} (ω : Fin L → X) (l : ℕ) : X :=
  ω ⟨l % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩

open scoped Classical in
/--
The origin given by `(fun _ => ⟨0, hR⟩, fun _ => (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos
_⟩))`.
-/
def origin (L J : ℕ) {R : ℕ} (hR : 1 ≤ R) : Draw L R J :=
  (fun _ => ⟨0, hR⟩, fun _ => (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩))

open scoped Classical in
theorem sum_uniform (J : ℕ) : ∑ a : Shift J, uniform a = 1 := by
  simp only [uniform, sum_const, card_univ, Shift, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
  push_cast
  rw [← sq, mul_inv_cancel₀ (by positivity)]

open scoped Classical in
theorem sum_prD_fin {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ d : Fin R, Rectangles.prD δK R d = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun h => Rectangles.prD δK R h)]
  exact Rectangles.sum_prD hδ hR

open scoped Classical in
theorem expect_D_fin {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ d : Fin R, Rectangles.prD δK R d * Rectangles.Dh δK d = Rectangles.Dbar δK R := by
  rw [Fin.sum_univ_eq_sum_range (fun h => Rectangles.prD δK R h * Rectangles.Dh δK h)]
  exact Rectangles.expect_D hδ hR

open scoped Classical in
theorem wθ_nonneg {L J : ℕ} {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) (ω : Draw L R J) :
    0 ≤ wθ L δK ω :=
  mul_nonneg (prod_nonneg fun k _ => (Rectangles.prD_pos hδ hR _).le)
    (prod_nonneg fun k _ => by unfold uniform; positivity)

open scoped Classical in
theorem sum_wθ {L J : ℕ} {δK : ℝ} {R : ℕ} (hδ : 0 < δK) (hR : 1 ≤ R) :
    ∑ ω : Draw L R J, wθ L δK ω = 1 := by
  unfold wθ
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (d : Fin R) => Rectangles.prD δK R d),
    ← Fintype.prod_sum (fun (_ : Fin L) (a : Shift J) => uniform a)]
  simp [sum_prD_fin hδ hR, sum_uniform]

open scoped Classical in
theorem sum_resample {L : ℕ} {X : Type} [Fintype X] (p : X → ℝ) (hp1 : ∑ d, p d = 1) (k : Fin L)
    (H : (Fin L → X) → X → ℝ) (hH : ∀ ω d d', H (Function.update ω k d') d = H ω d) :
    ∑ ω : Fin L → X, (∏ j, p (ω j)) * H ω (ω k) =
      ∑ ω : Fin L → X, (∏ j, p (ω j)) * ∑ d, p d * H ω d := by
  set r : (Fin L → X) → ℝ := fun ω => ∏ j ∈ univ.erase k, p (ω j) with hrdef
  have hw : ∀ ω : Fin L → X, ∏ j, p (ω j) = p (ω k) * r ω := fun ω =>
    (mul_prod_erase univ (fun j => p (ω j)) (mem_univ k)).symm
  have hr : ∀ (ω : Fin L → X) d, r (Function.update ω k d) = r ω := by
    intro ω d
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  let e : (Fin L → X) × X ≃ (Fin L → X) × X :=
    { toFun := fun x => (Function.update x.1 k x.2, x.1 k)
      invFun := fun x => (Function.update x.1 k x.2, x.1 k)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  set F : (Fin L → X) × X → ℝ := fun x => p (x.1 k) * r x.1 * (p x.2 * H x.1 x.2) with hF
  have h1 : ∑ ω : Fin L → X, (∏ j, p (ω j)) * ∑ d, p d * H ω d = ∑ x, F x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [hw, mul_sum]
  have h2 : ∑ x, F x = ∑ x, F (e x) := (Equiv.sum_comp e F).symm
  have h3 : ∀ x : (Fin L → X) × X,
      F (e x) = p x.2 * (p (x.1 k) * r x.1 * H x.1 (x.1 k)) := by
    rintro ⟨ω, d⟩
    have e1 : e (ω, d) = (Function.update ω k d, ω k) := rfl
    rw [e1, hF]
    simp only [Function.update_self, hr, hH]
    ring
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [h3]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, hp1, one_mul, hw]

open scoped Classical in
theorem resample_scale {L R J : ℕ} {δK : ℝ} (hδ : 0 < δK) (hR : 1 ≤ R) (k : Fin L)
    (H : Draw L R J → Fin R → ℝ)
    (hH : ∀ ω d d', H (Function.update ω.1 k d', ω.2) d = H ω d) :
    ∑ ω, wθ L δK ω * H ω (ω.1 k) =
      ∑ ω, wθ L δK ω * ∑ d : Fin R, Rectangles.prD δK R d * H ω d := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun (u : Fin L → Fin R) (v : Fin L → Shift J) =>
      wθ L δK (u,v) * ∑ d : Fin R, Rectangles.prD δK R d * H (u,v) d)]
  apply sum_congr rfl
  intro v _
  have hr := sum_resample (fun d : Fin R => Rectangles.prD δK R d) (sum_prD_fin hδ hR) k
    (fun u d => H (u,v) d) (fun u d d' => hH (u,v) d d')
  simpa only [wθ, mul_sum, mul_left_comm, mul_assoc, mul_comm] using
    congrArg (fun z : ℝ => (∏ j, uniform (v j)) * z) hr

open scoped Classical in
theorem resample_shift {L R J : ℕ} (δK : ℝ) (k : Fin L) (H : Draw L R J → Shift J → ℝ)
    (hH : ∀ ω a a', H (ω.1, Function.update ω.2 k a') a = H ω a) :
    ∑ ω, wθ L δK ω * H ω (ω.2 k) =
      ∑ ω, wθ L δK ω * ∑ a, uniform a * H ω a := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  have hr := sum_resample uniform (sum_uniform J) k
    (fun v a => H (u,v) a) (fun v a a' => hH (u,v) a a')
  simpa only [wθ, mul_sum, mul_assoc] using
    congrArg (fun z : ℝ => (∏ j, Rectangles.prD δK R (u j)) * z) hr

end Halving.Choices
