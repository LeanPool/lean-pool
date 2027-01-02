/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Transverse
public import LeanPool.Gichev.Three.Rolle

/-!
# A transverse pair in equal degrees
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

open Finset Real
/-- A triple on the unit sphere where both functions vanish. -/
def PairSet (f g : V) (w : ℝ × ℝ × ℝ) :=
  Unit3 w.1 w.2.1 w.2.2 ∧ f w.1 w.2.1 w.2.2 = 0 ∧ g w.1 w.2.1 w.2.2 = 0
/-- The zonal harmonic of degree n evaluated at the height coordinate. -/
def Z (n : ℕ) : V := fun _ _ t => (L n).eval t
/-- The first azimuthal mode formed by multiplying the height derivative of `Z n` by x. -/
def XZ (n : ℕ) : V := fun x _ t => x * (L n).derivative.eval t
lemma regular_eq {n : ℕ} {x y t : ℝ} (h : PairSet (Z n) (XZ n) (x, y, t)) :
    Regular (Z n) (XZ n) x y t := by
  change Unit3 x y t ∧ (L n).eval t = 0 ∧ x * (L n).derivative.eval t = 0 at h
  obtain ⟨hu, ht, hx⟩ := h
  have hn := simple ht
  have he := (mul_eq_zero.mp hx).resolve_right hn
  subst x
  have hy : y ≠ 0 := by
    intro h;subst y;unfold Unit3 at hu;apply interior ht;linarith
  intro i j k T h1 h2
  have D (p : ℝ[X]) : HasDerivAt (fun s => p.eval (t + s * k)) (p.derivative.eval t * k) 0 := by
    simpa [Function.comp_def] using!
      ((p.hasDerivAt (t + 0 * k)).comp (h:=fun s => t + s * k) 0 (line t k))
  have hk := (mul_eq_zero.mp ((D (L n)).unique h1)).resolve_left hn
  have hi := ((line 0 i).mul (D (L n).derivative)).unique h2
  simp only [zero_mul, add_zero] at hi
  rw [hk, mul_zero, zero_mul, zero_add, add_zero] at T
  exact ⟨(mul_eq_zero.mp hi).resolve_right hn, (mul_eq_zero.mp T).resolve_left hy, hk⟩

theorem transverse_equal (n : ℕ) :
    Represents n (Z n) ∧ Represents n (XZ n) ∧
    ∃ S : Finset (ℝ × ℝ × ℝ), S.card = 2 * n ∧
    (∀ w, w ∈ S ↔ PairSet (Z n) (XZ n) w) ∧
    ∀ x y t, (x, y, t) ∈ S → Regular (Z n) (XZ n) x y t := by
  refine ⟨represent (zonal n), ?_, ?_⟩
  · apply represent
    simpa [XZ, jet] using! mode_ok n 1 (by decide) 1
  obtain ⟨s, hs, hs1, hz⟩ := legendre_roots n
  let D : Finset ℝ := {1, -1}
  let phi (w : ℝ × ℝ) := ((0 : ℝ), w.1 * radius w.2, w.2)
  have hr (t : ℝ) (ht : t ∈ s) : 0 < radius t ∧ radius t ^ 2 = 1 - t ^ 2 := by
    have H : 0 < 1 - t ^ 2 := by nlinarith [(hs1 t ht).1, (hs1 t ht).2]
    exact ⟨Real.sqrt_pos.mpr H, Real.sq_sqrt H.le⟩
  have inj : Set.InjOn phi (D ×ˢ s : Finset _) := by
    rintro ⟨i, u⟩ hu ⟨j, v⟩ _ e
    simp only [phi, Prod.mk.injEq, true_and] at e
    obtain ⟨he, rfl⟩ := e
    rw [mul_right_cancel₀ (hr u (mem_product.mp hu).2).1.ne' he]
  have equ (w) : w ∈ (D ×ˢ s).image phi ↔ PairSet (Z n) (XZ n) w := by
    rcases w with ⟨x, y, t⟩
    change _ ↔ Unit3 x y t ∧ (L n).eval t = 0 ∧ x * (L n).derivative.eval t = 0
    constructor
    · intro hm
      obtain ⟨⟨i, t⟩, h, he⟩ := mem_image.mp hm
      simp only [phi, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hi, ht⟩ := mem_product.mp h
      change i ∈ D at hi
      have h2 : i ^ 2 = 1 := by
        simp only [mem_insert, mem_singleton, D] at hi
        rcases hi with rfl | rfl <;> norm_num
      refine ⟨?_, (hz _).mp ht, zero_mul _⟩
      change (0 : ℝ) ^ 2 + (i * radius t) ^ 2 + t ^ 2 = 1
      rw [mul_pow, h2, (hr t ht).2];ring
    rintro ⟨hu, hz0, hx⟩
    have hx0 := (mul_eq_zero.mp hx).resolve_right (simple hz0)
    subst x
    have ht := (hz t).mpr hz0
    have hy : y ^ 2 = radius t ^ 2 := by rw [(hr t ht).2]; unfold Unit3 at hu;linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl
    · exact mem_image.mpr ⟨(1, t), mem_product.mpr ⟨by simp [D], ht⟩, by simp [phi]⟩
    exact mem_image.mpr ⟨(-1, t), mem_product.mpr ⟨by simp [D], ht⟩, by simp [phi]⟩
  refine ⟨_, ?_, equ, fun x y t h => regular_eq ((equ _).mp h)⟩
  rw [card_image_of_injOn inj, card_product, hs, show D.card = 2 by norm_num [D]]
end SplitRoots
