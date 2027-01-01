/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sampling.Panel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Pencil

/-! # Ring-homomorphism screens and noise -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

open NSA Growth HX HX.Obj
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {X : C.Obj}

namespace Panel

variable (p : Panel)

/-- The map `ρ` is legal, sends `1` to the identity, and is additive and multiplicative into
endomorphisms. -/
structure Screen (ρ : p.hue → (X ⟶ₕ X)) : Prop where
  legal : Legal ρ
  one : ρ 1 = Hom.id _
  add (x y) : ρ (x + y) = ρ x + ρ y
  mul (x y) : ρ (x*y) = (ρ x).comp (ρ y)

/-- The leak of the image of `U` under `ρ x` into `U`. -/
def noise (ρ : p.hue → (X ⟶ₕ X)) (U : X.Sub) (x : p.hue) :=
  ((ρ x).image U).leak U

variable {p} {ρ : p.hue → (X ⟶ₕ X)}

@[legal] theorem legal_noise : Legal (@noise G _ C X p) := by unfold noise; legal

namespace Screen

theorem comm (h : p.Screen ρ) (x y : p.hue) :
    (ρ x).comp (ρ y) = (ρ y).comp (ρ x) := by
  rw [← h.mul, ← h.mul, show x*y = y*x by standardize; exact mul_comm ..]

theorem sub (h : p.Screen ρ) (x y : p.hue) :
    ρ (x-y) = ρ x - ρ y :=
  eq_sub_of_add_eq (by rw [← h.add, show (x-y)+y=x by standardize; abel])

theorem zero (h : p.Screen ρ) : ρ 0 = 0 := by
  rw [show (0 : p.hue) = 1-1 by standardize; simp, h.sub, sub_self]

theorem bijective (h : p.Screen ρ) {x} (u : p.unit x) : (ρ x).Bijective := by
  obtain ⟨y,e,f⟩ : ∃ y, x*y=1 ∧ y*x=1 := by
    standardize with u
    exact ⟨↑u.unit⁻¹, u.unit.mul_inv,u.unit.inv_mul⟩
  refine Hom.bijective_of_inverse (ρ y) (fun v => ?_) (fun v => ?_)
  · rw [← Hom.comp_apply, ← h.mul, f,h.one]; simp
  · rw [← Hom.comp_apply, ← h.mul, e,h.one]; simp

private theorem half (h : p.Screen ρ) (U : X.Sub) (n : ℕˢ) :
    p.noise ρ U (p.nat n) ≤ p.noise ρ U (p.nat (n/2)) := by
  let a := p.nat (n/2)
  have i : (ρ (p.nat n)).image U ≤ (ρ a).image U ⊔ U := by
    rw [Sub.le_iff]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hv
    have l : (ρ a) x ∈ₕ (ρ a).image U ⊔ U :=
      (show (ρ a).image U ≤ _ from le_sup_left) (Hom.mem_image_of_mem _ hx)
    have r : x ∈ₕ (ρ a).image U ⊔ U :=
      (show U ≤ _ from le_sup_right) hx
    rcases (show p.nat n = a+a ∨ p.nat n = a+a+1 by
      unfold a
      standardize
      push_cast
      have : n = n/2+n/2 ∨ n = n/2+n/2+1 := by omega
      rcases this with e|e
      · left; simpa using congrArg (fun t : ℕ => (t : p.R)) e
      · right; simpa using congrArg (fun t : ℕ => (t : p.R)) e) with e|e
    · simpa [e,h.add] using Sub.add_mem _ l l
    · simpa [e,h.add,h.one] using Sub.add_mem _ (Sub.add_mem _ l l) r
  refine (Sub.leak_mono_left i U).trans ?_
  change _ ≤ ((ρ a).image U).leak U
  rw [Sub.leak_eq,Sub.leak_eq,sup_assoc,sup_idem]

open IPred

open scoped Classical in
@[internal] private def pop (N : ℕˢ) (s : IPred (HFin N)) : ℕˢ :=
  ★((Finset.univ.filter s).card)

open scoped Classical in
theorem digits (h : p.Screen ρ) (U : X.Sub) (n N : ℕˢ)
    (m : G.Mod N) (b : n < 2 ^ N) : p.noise ρ U (p.nat n) = 0 := by
  have := G.small_hFin m
  have := h.legal
  have t := ipred_telescope
    (fun s => -p.noise ρ U (p.nat (n / 2^pop N s))) (by
      intro s i hi
      rw [show n / 2^pop N (plus i s) = n / 2^pop N s / 2 by
        standardize with hi
        push_cast
        rw [show @Finset.filter _ (fun j => j = i ∨ s j) (fun _ => Classical.propDecidable _)
              Finset.univ = insert i (Finset.univ.filter s) by ext; simp,
                  Finset.card_insert_of_notMem (by simp [hi]), pow_succ, Nat.div_div_eq_div_mul]]
      exact neg_le_neg (h.half U _))
  rw [show p.nat (n / 2^pop N fullP) = 0 by
      standardize with b; push_cast at b ⊢; simp [Nat.div_eq_of_lt b],
      show n / 2^pop N emptyP = n by standardize; simp] at t
  unfold noise at *
  rw [neg_le_neg_iff,h.zero] at t
  exact le_antisymm (t.trans (le_of_eq (Sub.leak_eq_zero.mpr (by
    rw [Sub.le_iff]; intro _ hx
    obtain ⟨_,_,rfl⟩ := Hom.mem_image.mp hx
    simp)))) (Sub.leak_nonneg _ _)

end Screen

end Panel

end OAI.NumberTheory.RankCircuits.SQ.Sampling
