/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.ProjectedCompression

/-! A symmetric slab with small conjugate boundary in the original
local group. This step projects the short representatives and the
products of powers separately. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S T : Finset (Perm (Window L A))}
  {g x b : Perm (Window L A)} {k i j m n p r : ℕ}

/-- The condition that every indicated conjugate of the element sends the smaller set into the
slab. -/
def Around (L : Local G) (D Z : Finset G) (g : G) : Prop :=
  ∀ x ∈ L.power D 72, ∀ b ∈ D, L.total (L.inv x) (L.total (L.total g x) b) ∈ Z

theorem repeated_mem (hg : g ∈ T) (m : ℕ) : g ^ m ∈ T ^ m := by
  simpa only [one_mul] using repeated (show g ∈ T ^ 1 by rwa [pow_one]) m

theorem Valid.repeated_product (V : Valid h T n) (hg : g ∈ T) (hm : m ≤ n) :
    L.Product (List.replicate m (atId h g)) (atId h (g ^ m)) := by
  have e : L.val (List.replicate m (atId h g)) = atId h (g ^ m) := by
    induction m with
    | zero => rw [List.replicate_zero, pow_zero]; rfl
    | succ m ih =>
      rw [List.replicate_succ, pow_succ',
        (V.step hg).total (V.act (by omega) (repeated_mem hg m)).loc le_rfl (by decide),
        ← ih (by omega)]
      rfl
  rw [← e]
  apply V.product (by simpa using hm)
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact mem_points.mpr ⟨_, hg, rfl⟩

theorem slab_contains (s : Alphabet S) (t : Alphabet T) (j p : ℕ) :
    S ⊆ slab S T j 1 p := by
  intro x hx
  apply slab_base s t (le_refl j) (le_refl p)
  exact mem_mul.mpr ⟨1, one_mem_pow (spin_alpha s t j).unit, x, by rwa [pow_one], one_mul _⟩

namespace Band
variable (P : Band h S T k i n)
include P

theorem steps (room : 2 * projectionPadding * p ≤ n * k ^ slabExponent)
    (hx : x ∈ (slab S T (i + 3 * projectionPadding) 1 p) ^ projectionPadding) : Acts h x 4 38 := by
  have subset := slab_pool P.s P.t (i := i) (k := projectionPadding) (r := 1) (p := p)
    (R := projectionPadding) (Nat.mul_one _).le room
  apply P.pool le_rfl (Nat.le_add_right _ _) le_rfl
  apply @subset x
  with_reducible exact hx

theorem valid (room : 2 * projectionPadding * p ≤ n * k ^ slabExponent) :
    Valid h (slab S T (i + 3 * projectionPadding) 1 p) projectionPadding :=
  ⟨slab_alpha P.s P.t _ _ _, by rw [projectionPadding_eq]; decide, fun _ hx =>
    (P.steps room hx).weaken le_rfl (by decide) (by decide) (by decide)⟩

theorem inside (room : 2 * projectionPadding * p ≤ n * k ^ slabExponent)
    (hx : x ∈ slab S T (i + 3 * projectionPadding) 1 p) : Acts h x 4 38 :=
  P.steps room (in_power (slab_alpha P.s P.t _ _ _).unit hx (by rw [projectionPadding_eq]; decide))

theorem test (hg : g ∈ T) (hm : m ≤ p) :
    g ^ m ∈ slab S T (i + 3 * projectionPadding) 1 p := by
  apply slab_base P.s P.t (le_refl _) hm
  exact mem_mul.mpr ⟨_, repeated_mem (spin_base P.s hg) m, 1, one_mem_pow P.s.unit, mul_one _⟩

theorem move (room : 2 * projectionPadding * p ≤ n * k ^ slabExponent)
    (large : 4 * n + k ^ monitoringExponent ≤ p)
    (hg : g ∈ T) (hm : m ≤ k ^ monitoringExponent) :
    Around L (points h (slab S T (i + 3 * projectionPadding) 1 p))
      (points h (slab S T (i + 3 * projectionPadding) 1 (4 * n + k ^ monitoringExponent + p)))
      (atId h (g ^ m)) := by
  intro x hx b hb
  have testRoom : projectionTestLength ≤ projectionPadding := by
    rw [projectionTestLength_eq, projectionPadding_eq]
    decide
  have member : x ∈ L.power (points h (slab S T (i + 3 * projectionPadding) 1 p))
      projectionTestLength :=
    (congrArg (fun length => x ∈ L.power (points h (slab S T (i + 3 * projectionPadding) 1 p))
      length) projectionTestLength_eq).mpr hx
  rw [(P.valid room).power testRoom] at member
  obtain ⟨y, hy, rfl⟩ := mem_points.mp member
  obtain ⟨z, hz, rfl⟩ := mem_points.mp hb
  have lengthRoom : 2 * projectionTestLength * p ≤ n * k ^ slabExponent :=
    (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 testRoom)).trans room
  obtain ⟨w, aw, e, c⟩ := P.short_conj lengthRoom hy
  have a := (spin_alpha P.s P.t (i + 3 * projectionPadding)).pad (c _ hg m)
    (by omega : 4 * n + m ≤ 4 * n + k ^ monitoringExponent)
  have ag := P.inside room (P.test hg (by omega : m ≤ p))
  exact mem_points.mpr ⟨_, slab_left P.s P.t a hz, conjugate_value aw ag (P.inside room hz) e⟩

theorem valid_inner : Valid h T (k ^ monitoringExponent) := by
  have kp : 0 < k := by have := P.k2; omega
  have low : k ^ monitoringExponent ≤ n * k ^ slabExponent :=
    (Nat.pow_le_pow_right kp (by decide)).trans
    (Nat.le_mul_of_pos_left _ P.np)
  refine ⟨P.t, Nat.one_le_pow _ _ kp,?_⟩
  intro g hg
  have a := P.spin (le_refl _) (low.trans (Nat.le_add_right _ n))
    (pow_subset_pow_left (spin_base P.s) hg)
  exact a.weaken le_rfl (by decide) (by decide) (by decide)

end Band

end BGT.Root
