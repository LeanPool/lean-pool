/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.FaceFlow

/-!
# One word per face

A face has no preferred start. We take its quotient representative, go once
around the face, and invert the resulting product. Changing the start
conjugates the product, so its triviality is independent of this choice.
-/

@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

private theorem iff_of_orbit (σ : Equiv.Perm D) (P : D → Prop)
    (step : ∀ a, P a ↔ P (σ a)) {d e : D} (h : orbit σ d e) : P d ↔ P e := by
  change Relation.EqvGen (fun a b => σ a = b) d e at h
  induction h with
  | rel a b h => subst b; exact step a
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

namespace Ribbon

variable (r : Ribbon G m D)

/-- Concatenate two directed walks, starting the second at the terminal dart. -/
theorem walk_add (d : D) (n k : ℕ) :
    r.walk d (n+k) = r.walk d n * r.walk ((r.face ^ n) d) k := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.succ_add, walk, ih, walk, pow_succ, Equiv.Perm.mul_apply, mul_assoc]

/-- Operator composition appends each new inverse label on the left. -/
theorem walk_inv_succ (d : D) (n : ℕ) :
    (r.walk d (n+1))⁻¹ = (r.coeff (r.θ ((r.face ^ n) d)))⁻¹ * (r.walk d n)⁻¹ := by
  rw [r.walk_add d n 1, mul_inv_rev]
  simp only [walk, mul_one]

/-- Rotate the basepoint of a closed walk by one step. -/
theorem walk_rotate (d : D) (n : ℕ) (hn : (r.face ^ n) d = d) :
    r.walk d n * r.coeff (r.θ d) = r.coeff (r.θ d) * r.walk (r.face d) n := by
  have he := r.walk_add d n 1
  simp only [hn, walk, mul_one] at he
  exact he.symm

theorem trivialAt_step (d : D) : r.TrivialAt d ↔ r.TrivialAt (r.face d) := by
  have closed (n : ℕ) : (r.face ^ n) (r.face d) = r.face d ↔ (r.face ^ n) d = d := by
    have e : (r.face ^ n) (r.face d) = r.face ((r.face ^ n) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    rw [e, r.face.injective.eq_iff]
  constructor
  · intro h n hn
    have hd := (closed n).mp hn
    apply mul_left_cancel (a := r.coeff (r.θ d))
    rw [← r.walk_rotate d n hd, h n hd, one_mul, mul_one]
  · intro h n hn
    apply mul_right_cancel (b := r.coeff (r.θ d))
    rw [r.walk_rotate d n hn, h n ((closed n).mpr hn), mul_one, one_mul]

theorem trivialAt_orbit {d e : D} (h : orbit r.face d e) :
    r.TrivialAt d ↔ r.TrivialAt e :=
  iff_of_orbit _ _ r.trivialAt_step h

omit [Group G] in
/-- Two occurrences of the same dart give a return at the difference of indices. -/
theorem face_pow_sub (d : D) {i j : ℕ} (hij : i ≤ j)
    (he : (r.face ^ i) d = (r.face ^ j) d) : (r.face ^ (j-i)) d = d := by
  apply (r.face ^ i).injective
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
  exact he.symm

omit [Group G] in
theorem exists_face_return [Finite D] (d : D) :
    ∃ n : ℕ, 0 < n ∧ (r.face ^ n) d = d := by
  let f : ℕ → D := fun n => (r.face ^ n) d
  have hf : ¬ Function.Injective f := fun h => Infinite.not_finite (Finite.of_injective f h)
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hf
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, Nat.sub_pos_of_lt h, r.face_pow_sub d h.le he⟩
  · exact ⟨_, Nat.sub_pos_of_lt h, r.face_pow_sub d h.le he.symm⟩

end Ribbon

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V) [Fintype D]

open scoped Classical in
/-- Least positive return time at the chosen representative. -/
def faceLength (z : C.Faces) : ℕ := Nat.find (C.ribbon.exists_face_return z.out)

open scoped Classical in
theorem faceLength_pos (z : C.Faces) : 0 < C.faceLength z :=
  (Nat.find_spec (C.ribbon.exists_face_return z.out)).1

open scoped Classical in
theorem faceLength_return (z : C.Faces) :
    (C.ribbon.face ^ C.faceLength z) z.out = z.out :=
  (Nat.find_spec (C.ribbon.exists_face_return z.out)).2

open scoped Classical in
theorem faceLength_min (z : C.Faces) {n : ℕ} (hn : 0 < n)
    (h : (C.ribbon.face ^ n) z.out = z.out) : C.faceLength z ≤ n :=
  Nat.find_min' (C.ribbon.exists_face_return z.out) ⟨hn, h⟩

/-- The order of multiplication for the phase formula is inverse to the walk. -/
def faceWord (z : C.Faces) : G := (C.ribbon.walk z.out (C.faceLength z))⁻¹

theorem faceWord_eq_one_iff_out (z : C.Faces) :
    C.faceWord z = 1 ↔ C.ribbon.TrivialAt z.out := by
  rw [faceWord, inv_eq_one]
  refine ⟨?_, fun h => h _ (C.faceLength_return z)⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hz : n = 0
    · simp [hz, Ribbon.walk]
    have hle := C.faceLength_min z (Nat.pos_of_ne_zero hz) hn
    have hlt : n - C.faceLength z < n := Nat.sub_lt (Nat.pos_of_ne_zero hz) (C.faceLength_pos z)
    have hret := C.ribbon.face_pow_sub z.out hle ((C.faceLength_return z).trans hn.symm)
    have ht := C.ribbon.walk_add z.out (C.faceLength z) (n-C.faceLength z)
    rw [Nat.add_sub_of_le hle, C.faceLength_return z, h, ih _ hlt hret, one_mul] at ht
    exact ht

theorem faceWord_eq_one_iff (d : D) :
    C.faceWord (C.faceOf d) = 1 ↔ C.ribbon.TrivialAt d :=
  (C.faceWord_eq_one_iff_out _).trans
    (C.ribbon.trivialAt_orbit (Quotient.exact (C.faceOf d).out_eq))

omit [Fintype D] in
/-- Each dart in one turn lies on the given face. -/
theorem faceOf_pow (z : C.Faces) (i : ℕ) :
    C.faceOf ((C.ribbon.face ^ i) z.out) = z := by
  induction i with
  | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using z.out_eq
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (C.faceOf_step _).trans ih

/-- No dart occurs twice before the first return. -/
theorem face_pow_injective (z : C.Faces) {i j : ℕ}
    (hi : i < C.faceLength z) (hj : j < C.faceLength z)
    (he : (C.ribbon.face ^ i) z.out = (C.ribbon.face ^ j) z.out) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := C.faceLength_min z (Nat.sub_pos_of_lt h) (C.ribbon.face_pow_sub z.out h.le he)
    omega
  · exact h
  · have := C.faceLength_min z (Nat.sub_pos_of_lt h) (C.ribbon.face_pow_sub z.out h.le he.symm)
    omega

/-- Traversing one complete cycle covers the entire face fiber. -/
theorem exists_face_pow (z : C.Faces) {d : D} (hd : C.faceOf d = z) :
    ∃ i < C.faceLength z, (C.ribbon.face ^ i) z.out = d := by
  let P (e : D) : Prop := ∃ i < C.faceLength z, (C.ribbon.face ^ i) z.out = e
  have hp := C.faceLength_pos z
  have step (e : D) : P e ↔ P (C.ribbon.face e) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i+1 = C.faceLength z
      · refine ⟨0, hp, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ', h, C.faceLength_return z]
        rfl
      · exact ⟨i+1, by omega, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero =>
        refine ⟨C.faceLength z - 1, by omega, C.ribbon.face.injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp, C.faceLength_return z]
        exact he
      | succ i =>
        rw [pow_succ', Equiv.Perm.mul_apply] at he
        exact ⟨i, by omega, C.ribbon.face.injective he⟩
  have h : orbit C.ribbon.face z.out d := Quotient.exact (z.out_eq.trans hd.symm)
  exact (iff_of_orbit _ P step h).mp ⟨0, hp, rfl⟩

open scoped Classical in
/-- Thus the phase prescription on the quotient equals the sum along a walk. -/
theorem sum_face_cycle {A : Type*} [AddCommMonoid A] (z : C.Faces) (γ : D → A) :
    (∑ i ∈ Finset.range (C.faceLength z), γ ((C.ribbon.face ^ i) z.out)) =
      ∑ d, if C.faceOf d = z then γ d else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (C.ribbon.face ^ i) z.out) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.faceOf_pow z i⟩
  · intro i hi j hj he
    exact C.face_pow_injective z (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  · intro d hd
    obtain ⟨i, hi, he⟩ := C.exists_face_pow z (Finset.mem_filter.mp hd).2
    exact ⟨i, Finset.mem_range.mpr hi, he⟩

/-- Use lengths of the form n+1 to match the cyclic shift phase theorem. -/
def facePred (z : C.Faces) : ℕ := C.faceLength z - 1

theorem facePred_succ (z : C.Faces) : C.facePred z + 1 = C.faceLength z :=
  Nat.sub_add_cancel (C.faceLength_pos z)

open scoped Classical in
/-- Coordinates start at the representative used to define the word. -/
def faceEquiv : (Σ z, Fin (C.facePred z + 1)) ≃ D :=
  Equiv.ofBijective (fun p => (C.ribbon.face ^ p.2.val) p.1.out) (by
    constructor
    · rintro ⟨z, i⟩ ⟨w, j⟩ he
      change (C.ribbon.face ^ i.val) z.out = (C.ribbon.face ^ j.val) w.out at he
      have hw : z = w :=
        (C.faceOf_pow z i.val).symm.trans ((congrArg C.faceOf he).trans (C.faceOf_pow w j.val))
      subst w
      have hij : i = j := Fin.ext (C.face_pow_injective z
        (by simpa only [C.facePred_succ] using i.isLt)
        (by simpa only [C.facePred_succ] using j.isLt) he)
      subst j
      rfl
    · intro d
      obtain ⟨i, hi, he⟩ := C.exists_face_pow (C.faceOf d) rfl
      exact ⟨⟨C.faceOf d, ⟨i, by rw [C.facePred_succ]; exact hi⟩⟩, he⟩)

theorem faceEquiv_zero (z : C.Faces) : C.faceEquiv ⟨z, 0⟩ = z.out := rfl

theorem faceEquiv_symm_fst (d : D) : (C.faceEquiv.symm d).1 = C.faceOf d := by
  obtain ⟨⟨z, i⟩, rfl⟩ := C.faceEquiv.surjective d
  rw [C.faceEquiv.symm_apply_apply]
  exact (C.faceOf_pow z i.val).symm

theorem faceEquiv_step (z : C.Faces) (i : Fin (C.facePred z + 1)) :
    C.ribbon.face (C.faceEquiv ⟨z, i⟩) = C.faceEquiv ⟨z, i+1⟩ := by
  change C.ribbon.face ((C.ribbon.face ^ i.val) z.out) =
    (C.ribbon.face ^ (i+1).val) z.out
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hi : i.val < C.faceLength z := by simpa only [C.facePred_succ] using i.isLt
  have he : (i+1).val = (i.val+1) % C.faceLength z := by
    rw [Fin.val_add, Fin.val_one', ← C.facePred_succ z, Nat.add_mod_mod]
  rw [he]
  by_cases h : i.val+1 = C.faceLength z
  · rw [h, Nat.mod_self, C.faceLength_return z]; rfl
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < C.faceLength z)]

end ClosedDiagram
end IdentitySystem.Diagrams
