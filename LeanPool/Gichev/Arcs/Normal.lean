/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Residue

/-!
# Normal forms in the homogeneous quotient
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable {F G : Form}
/-- The fixed real coordinate space of dimension `n²` for the homogeneous quotient. -/
abbrev SpaceA := QuotientSpace
/-- Reduction modulo `(f, g)` in degree `m` with a linear choice of homogeneous representatives. -/
structure Lift (n m : ℕ) (f g : Form) where
  /-- The linear map taking a degree-`m` form to its coordinates modulo `(f, g)`. -/
  red : Form →ₗ[ℝ] SpaceA n
  /-- A linear section of `red` choosing a degree-`m` representative for each class. -/
  give : SpaceA n →ₗ[ℝ] Form
  degree : ∀ x, (give x).IsHomogeneous m
  section_eq : ∀ x, red (give x) = x
  exact_eq : ∀ p : Form, p.IsHomogeneous m → (red p = 0 ↔ p ∈ relations f g)

theorem Lift.exists_of_motion (R : Motion n m f g F G)
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) :
    ∃ B : Lift n m f g, B.red = R.reduce 0 := by
  let L := (R.reduce 0).comp (slice m).subtype
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨p, hp, he⟩ := R.covers w
    exact ⟨⟨p, hp⟩, he⟩
  obtain ⟨U, hU⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have he := (R.ideal_kernel hf hg hF hG).self_of_nhds
  simp only [deformation_zero] at he
  exact ⟨⟨R.reduce 0, (slice m).subtype.comp U, fun z => (U z).property,
    fun z => LinearMap.congr_fun hU z, he⟩, rfl⟩

theorem Lift.equiv (B : Lift n m f g) {x y : Form}
    (hx : x.IsHomogeneous m) (hy : y.IsHomogeneous m) :
    B.red x = B.red y ↔ rho f g x = rho f g y := by
  rw [← sub_eq_zero, ← map_sub, B.exact_eq _ (hx.sub hy), eq_class]

theorem Lift.represent (B : Lift n m f g) (hp : p.IsHomogeneous m) :
    rho f g (B.give (B.red p)) = rho f g p :=
  (B.equiv (B.degree _) hp).mp (B.section_eq _)

variable (d : SectionData n f g a b)
include d
theorem nextSlice (hm : m = n - 1 + (n - 1)) (B : Lift n m f g)
    {w : Form} (hw : w.IsHomogeneous (m + 1)) :
    ∃ z : Form, z.IsHomogeneous m ∧ rho f g w = rho f g (Plane a b * z) := by
  obtain ⟨R⟩ := motion_nonempty (m := m + 1) d.hn
    (Or.inr (by have := d.hn;omega)) d.hf d.hg d.hf d.hg d.f0 d.g0 d.fg
  obtain ⟨C', _⟩ := Lift.exists_of_motion R d.hf d.hg d.hf d.hg
  let U := C'.red.comp ((LinearMap.mulLeft ℝ (Plane a b)).comp B.give)
  have hu : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh : (Plane a b * B.give x).IsHomogeneous (m + 1) := by
      simpa only [add_comm 1 m] using (plane_degree a b).mul (B.degree x)
    have he := d.reg _ ((C'.exact_eq _ hh).mp hx)
    exact (B.section_eq x).symm.trans ((B.exact_eq _ (B.degree x)).mpr he)
  obtain ⟨v, hv⟩ := (LinearMap.surjective_of_injective hu) (C'.red w)
  refine ⟨B.give v, B.degree v, (C'.equiv hw ?_).mp hv.symm⟩
  simpa only [add_comm 1 m] using (plane_degree a b).mul (B.degree v)

theorem down {k : ℕ} {p : Form} (hm : m = n - 1 + (n - 1)) (B : Lift n m f g)
    (hk : k > m) (hp : p.IsHomogeneous k) :
    ∃ z : Form, z.IsHomogeneous (k - 1) ∧ rho f g p = rho f g (Plane a b * z) := by
  by_cases he : k = m + 1
  · subst k; rw [Nat.add_sub_cancel]
    exact nextSlice d hm B hp
  have hq (q : Form) (hq : q.IsHomogeneous (k - 1)) (i : Fin 3) :
      ∃ z : Form, z.IsHomogeneous (k - 1) ∧ rho f g (q * X i) = rho f g (Plane a b * z) := by
    obtain ⟨v, hv, he'⟩ := down hm B (by omega : k - 1 > m) hq
    refine ⟨v * X i, ?_, ?_⟩
    · simpa only [show k - 1 - 1 + 1 = k - 1 by omega] using hv.mul (isHomogeneous_X ℝ i)
    · rw [map_mul, he', ← map_mul, mul_assoc]
  obtain ⟨A, D, _, _, hA, hD, _, e⟩ := express hp
  let r : ℝ := eval (pt (0, 0)) p
  let v : Form := C r * X 2 ^ (k - 1)
  have hv : v.IsHomogeneous (k - 1) := (isHomogeneous_X_pow _ _).C_mul _
  obtain ⟨s, hs, es⟩ := hq _ (hA (0, 0)) 0
  obtain ⟨t, ht, et⟩ := hq _ (hD (0, 0)) 1
  obtain ⟨u, hu, eu⟩ := hq _ hv 2
  have ep : p = A (0, 0) * X 0 + D (0, 0) * X 1 + v * X 2 := by
    simpa only [v, r, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k),
      map_zero, zero_mul, sub_zero] using e (0, 0)
  refine ⟨s + t + u, (hs.add ht).add hu, ?_⟩
  rw [ep, map_add, map_add, es, et, eu, ← map_add, ← map_add, mul_add, mul_add]
termination_by k

theorem normal (hm : m = n - 1 + (n - 1)) (B : Lift n m f g) (l : ℕ)
    (hp : p.IsHomogeneous (m + l)) :
    ∃ z : Form, z.IsHomogeneous m ∧ rho f g p = rho f g (Plane a b ^ l * z) := by
  induction l generalizing p with
  | zero => exact ⟨p, hp, by simp⟩
  | succ l ih =>
    obtain ⟨w, hw, he⟩ := down d hm B (show m + l.succ > m by omega) hp
    rw [show m + l.succ - 1 = m + l by omega] at hw
    obtain ⟨z, hz, hz'⟩ := ih hw
    exact ⟨z, hz, by rw [he, map_mul, hz', ← map_mul, ← mul_assoc, ← pow_succ']⟩

end ForgetDB.Harmonics.Signed.Gichev.ELK
