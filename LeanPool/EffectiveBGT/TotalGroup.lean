/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Subgroup
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

/-! # Total group in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Global
open scoped Pointwise
variable {G : Type} [Group G] {Q M : Type} [Group M]

open Classical in
/-- The local multiplication structure induced by an ordinary group. -/
def total (G : Type) [Group G] : Local G where
  e := 1
  inv := Inv.inv
  mul a b c := a * b = c
  unique p q := p.symm.trans q
  assoc := by
    rintro a b c _ _ _ _ rfl rfl rfl rfl
    exact mul_assoc _ _ _
  left := one_mul
  right := mul_one
  leftInv := inv_mul_cancel
  rightInv := mul_inv_cancel

@[simp] theorem total_inv (x : G) : (total G).inv x = x⁻¹ := rfl

open Classical in
theorem product (l : List G) : (total G).Product l l.prod :=
  ⟨List.prod, rfl, by simp, rfl, fun _ _ _ _ _ => (List.prod_append).symm⟩

section
variable [DecidableEq G] {A : Finset G}

open Classical in
theorem power (A : Finset G) (n : ℕ) : (total G).power A n = ↑(A ^ n) := by
  ext x
  constructor
  · rintro ⟨w, ⟨rfl, mem⟩, p⟩
    rw [p.unique _ (product w)]
    clear p
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Finset.mem_mul.mpr ⟨a, mem a (by simp), _, ih (by intro y hy; exact mem y (by simp
          [hy])), rfl⟩
  · change x ∈ A ^ n → _
    induction n generalizing x with
    | zero =>
      simp only [pow_zero, Finset.mem_one]
      rintro rfl
      exact ⟨[], ⟨rfl, by simp⟩, product []⟩
    | succ n ih =>
      rw [pow_succ', Finset.mem_mul]
      rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨w, ⟨hw, mw⟩, p⟩ := ih z hz
      rw [p.unique _ (product w)]
      refine ⟨y::w, ⟨by simp [hw],?_⟩, product (y::w)⟩
      simpa using And.intro hy mw

open Classical in
theorem approx {K : ℝ} (one : (1 : G) ∈ A) (inv : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ X ⊆ A ^ 3 ∧
      (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) : (total G).Approximate K A := by
  obtain ⟨X, e, i, s, c, b⟩ := cover
  rw [sq] at b
  refine ⟨⟨one, inv⟩, fun w _ => ⟨_, product w⟩, X, ⟨e, i⟩,?_, c,?_⟩
  · rw [power]; exact s
  intro x hx
  exact Finset.mem_mul.mp (b (Finset.mem_mul.mpr hx))

end

namespace Window
variable (D : (total G).QuotientData Q)

open Classical in
/-- The subgroup of the ambient total group specified as the kernel of the local quotient. -/
def kernel : Subgroup G where
  carrier := D.H
  one_mem' := D.groupH.1.1
  inv_mem' := D.groupH.1.2 _
  mul_mem' := by
    intro x y hx hy
    obtain ⟨z, hz, m⟩ := D.groupH.2 x hx y hy
    exact (show x * y = z from m).symm ▸ hz

open Classical in
theorem conjugate {x y : G} (hx : x ∈ D.W) (hy : y ∈ kernel D) :
    x * y * x⁻¹ ∈ kernel D := by
  have inv : x⁻¹ ∈ D.W := D.symW.2 _ hx
  have e : (1 : G) ∈ D.W := D.symW.1
  have b := D.inW hy
  have v : x * y * x⁻¹ ∈ D.V := by
    apply D.six.2
    refine ⟨[x, y, x⁻¹, 1, 1, 1], ⟨rfl, by simp [hx, b, inv, e]⟩,?_⟩
    simpa [mul_assoc] using product [x, y, x⁻¹, 1, 1, 1]
  apply D.normal x (D.inV hx) y hy _ v
  simpa [mul_assoc] using product [x, y, x⁻¹]

open Classical in
theorem normalizes {x : G} (hx : x ∈ D.W) : x ∈ Subgroup.normalizer (kernel D) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨conjugate D hx, fun h => ?_⟩
  have b := conjugate D (show x⁻¹ ∈ D.W from D.symW.2 x hx) h
  simpa [mul_assoc] using b

open Classical in
theorem fiber {x y : G} (hx : x ∈ D.W) (hy : y ∈ D.W) (e : D.π x = D.π y) :
    x * y⁻¹ ∈ kernel D := by
  obtain ⟨z, h, m⟩ := (D.fibers x hx y hy).mp e
  exact (show x * y⁻¹ = z from m).symm ▸ h

open Classical in
theorem kernel_pi {x : G} (hx : x ∈ kernel D) : D.π x = D.quotient.e := by
  rw [← D.identity]
  exact (D.fibers x (D.inW hx) _ D.symW.1).mpr ⟨x, hx, show x * (1 : G)⁻¹ = x by simp⟩

variable {U : Subgroup G} (f : U →* M)

open Classical in
/-- Relate a local class to the image of one of its representatives. -/
def Represents (q : Q) (m : M) : Prop :=
  ∃ x : U, x.val ∈ D.W ∧ D.π x.val = q ∧ f x = m

variable (sub : kernel D ≤ U) (kill : (kernel D).subgroupOf U ≤ f.ker)
include sub kill

open Classical in
theorem transfer {q : Q} {m : M} (h : Represents D f q m)
    {y : G} (hy : y ∈ D.W) (ey : D.π y = q) :
    ∃ b : y ∈ U, f ⟨y, b⟩ = m := by
  obtain ⟨x, hx, ex, rfl⟩ := h
  have k := fiber D hy hx (ey.trans ex.symm)
  have b : y ∈ U := by simpa using U.mul_mem (sub k) x.property
  refine ⟨b,?_⟩
  have t : f ((⟨y, b⟩ : U) * x⁻¹) = 1 := kill k
  rwa [map_mul, map_inv, mul_inv_eq_one] at t

open Classical in
theorem multiply {a b c : Q} {u v : M} (ha : Represents D f a u)
    (hb : Represents D f b v) (m : D.quotient.mul a b c) : Represents D f c (u * v) := by
  obtain ⟨x, hx, y, hy, z, hz, ex, ey, ez, p⟩ := (D.graph _ _ _).mp m
  obtain ⟨bx, fx⟩ := transfer D f sub kill ha hx ex
  obtain ⟨by', fy⟩ := transfer D f sub kill hb hy ey
  change x * y = z at p
  subst z
  exact ⟨(⟨x, bx⟩ : U) * ⟨y, by'⟩, hz, ez, by rw [map_mul, fx, fy]⟩

open Classical in
omit sub kill in
theorem inverse {q : Q} {m : M} (h : Represents D f q m) :
    Represents D f (D.quotient.inv q) m⁻¹ := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨x⁻¹, D.symW.2 _ hx, D.inverse _ hx, map_inv _ _⟩

variable {r : ℕ} {u : Fin r → Q} {g : Fin r → M}

open Classical in
/-- Interpret a signed letter as its generator or the inverse generator. -/
def signed (g : Fin r → M) (l : Local.Letter r) : M :=
  if l.2 then g l.1 else (g l.1)⁻¹

open Classical in
/-- Take the product of the interpretations of the letters of a word. -/
def eval (g : Fin r → M) (w : Local.Word r) : M := (w.map (signed g)).prod

open Classical in
theorem word (lift : ∀ i, Represents D f (u i) (g i)) (w : Local.Word r) {q : Q}
    (prod : D.quotient.Product (w.map (D.quotient.readLetter u)) q) :
    Represents D f q (eval g w) := by
  induction w generalizing q with
  | nil =>
    rw [prod.nil _]
    exact ⟨1, D.symW.1, D.identity, map_one f⟩
  | cons a w ih =>
    obtain ⟨x, y, hx, hy, m⟩ := prod.cut _ [D.quotient.readLetter u a] (w.map _) rfl
    rw [hx.single _] at m
    have h : Represents D f (D.quotient.readLetter u a) (signed g a) := by
      unfold Local.readLetter signed
      split
      · exact lift _
      exact inverse D f (lift _)
    exact multiply D f sub kill h (ih hy) m

open Classical in
theorem same {q : Q} {x y : M} (hx : Represents D f q x) (hy : Represents D f q y) : x = y := by
  obtain ⟨z, hz, ez, rfl⟩ := hx
  obtain ⟨_, e⟩ := transfer D f sub kill hy hz ez
  exact e

end Window
end BGT.Global
