/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Colored

/-! Counting the vertices and bands directly from the permutations. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams

universe u
variable {G : Type u} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

theorem orbit_invariant (p : Equiv.Perm D) (f : D → V)
    (h : ∀ d, f (p d) = f d) {x y : D} (hxy : orbit p x y) : f x = f y := by
  change Relation.EqvGen (fun d e => p d = e) x y at hxy
  induction hxy with
  | rel a b hab => exact (h a).symm.trans (congrArg f hab)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

/-- Identify the orbit classes of a permutation with the fibers of a chosen projection. -/
def orbitEquiv (p : Equiv.Perm D) (f : D → V) (s : V → D)
    (h : ∀ d, f (p d) = f d) (hs : ∀ v, f (s v) = v)
    (ho : ∀ d, orbit p d (s (f d))) : Quotient (orbit p) ≃ V where
  toFun := Quotient.lift f (fun _ _ hxy => orbit_invariant p f h hxy)
  invFun v := Quotient.mk _ (s v)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun d => ?_
    exact (Quotient.sound (ho d)).symm
  right_inv := hs

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V)

private theorem consecutive (v : V) (i : Fin (rows (C.atlas.row v)).n) :
    orbit C.ribbon.σ (C.atlas.disk ⟨v,i.succ⟩) (C.atlas.disk ⟨v,i.castSucc⟩) := by
  by_cases h : C.atlas.orient v = 1
  · apply (orbit C.ribbon.σ).symm
    apply Relation.EqvGen.rel
    rw [C.atlas.next, ite_eq_left h]
    simp [Row.next]
  · apply Relation.EqvGen.rel
    rw [C.atlas.next, ite_eq_right h]
    simp [Row.prev]

/-- Every cycle around a disk is determined by its vertex. -/
theorem vertex_count :
    Nat.card (Quotient (orbit C.ribbon.σ)) = Nat.card V := by
  let e := Equiv.ofBijective C.atlas.disk ⟨C.atlas.disk.injective, C.cover⟩
  let f (d : D) := (e.symm d).1
  let s (v : V) := C.atlas.disk ⟨v,0⟩
  have hf (v : V) (i : (rows (C.atlas.row v)).Pos) : f (C.atlas.disk ⟨v,i⟩) = v :=
    congrArg Sigma.fst (e.symm_apply_apply ⟨v,i⟩)
  refine Nat.card_congr (orbitEquiv _ f s ?_ (fun v => hf v 0) ?_)
  · intro d
    obtain ⟨⟨v,i⟩, rfl⟩ := C.cover d
    rw [C.atlas.next, hf, hf]
  · intro d
    obtain ⟨⟨v,i⟩, rfl⟩ := C.cover d
    rw [hf]
    induction i using Fin.induction with
    | zero => exact (orbit C.ribbon.σ).refl _
    | succ i ih => exact (orbit C.ribbon.σ).trans' (C.consecutive v i) ih

/-- A band contains exactly one positive and one negative dart. -/
theorem band_count [Finite D] :
    2 * Nat.card (Quotient (orbit C.ribbon.θ)) = Nat.card D := by
  let P := {d : D // C.ribbon.sign d = 1}
  let f (d : D) : P :=
    if h : C.ribbon.sign d = 1 then ⟨d,h⟩ else
      ⟨C.ribbon.θ d, by rw [C.ribbon.opposite, (C.sign_unit d).resolve_left h]; decide⟩
  have hf (d : D) : f (C.ribbon.θ d) = f d := by
    apply Subtype.ext
    rcases C.sign_unit d with h | h <;> simp [f, C.ribbon.opposite, h, C.ribbon.involutive]
  have hs (v : P) : f v.val = v := by simp [f, v.property]
  have ho (d : D) : orbit C.ribbon.θ d (f d).val := by
    dsimp [f]
    split
    · exact (orbit C.ribbon.θ).refl _
    · exact Relation.EqvGen.rel _ _ rfl
  have hq := Nat.card_congr (orbitEquiv _ f Subtype.val hf hs ho)
  let e : D ≃ P ⊕ P :=
    { toFun := fun d => if C.ribbon.sign d = 1 then Sum.inl (f d) else Sum.inr (f d)
      invFun := Sum.elim Subtype.val (fun v => C.ribbon.θ v.val)
      left_inv := by
        intro d
        rcases C.sign_unit d with h | h <;> simp [f,h,C.ribbon.involutive]
      right_inv := by
        rintro (v|v) <;> simp [C.ribbon.opposite, v.property, hf, hs] }
  rw [hq, Nat.card_congr e, Nat.card_sum, two_mul]

/-- Euler's equality in naturals, without truncated subtraction. -/
theorem euler [Finite D] [Finite V] [Nonempty D]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar) :
    Nat.card (Quotient (orbit C.ribbon.θ)) + 2 =
      Nat.card V + Nat.card (Quotient (orbit C.ribbon.face)) := by
  have h : Nat.card (Quotient C.ribbon.components) = 1 := by
    unfold Ribbon.Connected at hc
    rw [hc]
    let : Subsingleton (Quotient (⊤ : Setoid D)) :=
      ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => Quotient.sound trivial⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨Quotient.mk _ (Classical.arbitrary D)⟩⟩
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  unfold Ribbon.Planar at hp
  rw [C.vertex_count,h,← C.band_count] at hp
  omega

/-- The two orientations of each row contribute equally many vertices. -/
theorem signed_vertex_count [Finite D] [Fintype V]
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Nat.card V = 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) := by
  classical
  have count (s : ℤ) :
      ∑ i, diskCount C.atlas.row C.atlas.orient i s =
        ∑ v, if C.atlas.orient v = s then 1 else (0 : ℕ) := by
    have hrow (i : Fin m) : diskCount C.atlas.row C.atlas.orient i s =
        ∑ v, if C.atlas.row v = i ∧ C.atlas.orient v = s then 1 else (0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp [diskCount]
    simp only [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_eq_single (C.atlas.row v)]
    · simp
    · intro i hi
      simp [Ne.symm hi]
  have hsum : ∑ i, diskCount C.atlas.row C.atlas.orient i 1 =
      ∑ i, diskCount C.atlas.row C.atlas.orient i (-1) :=
    Finset.sum_congr rfl fun i _ => C.balance hw i
  rw [two_mul]
  calc
    Nat.card V = ∑ _v : V, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
    _ = _ := by
      conv_rhs => rhs; rw [hsum]
      rw [count, count, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rcases C.atlas.polarity v with h | h <;> simp [h]

theorem euler_balance [Finite D] [Fintype V] [Nonempty D]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Nat.card (Quotient (orbit C.ribbon.θ)) + 2 =
      2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) +
        Nat.card (Quotient (orbit C.ribbon.face)) := by
  rw [C.euler hc hp, C.signed_vertex_count hw]

end ClosedDiagram
end IdentitySystem.Diagrams
