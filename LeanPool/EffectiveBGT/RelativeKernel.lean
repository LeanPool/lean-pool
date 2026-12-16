/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeCentral

/-! A group whose lower central series enters a finite subgroup is
virtually nilpotent. Its short generating set and relative growth
also bound its common-powers rank. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] {K H D A U : Subgroup G} {x y : G}

open Classical in
/-- The condition that a term of the lower central series is finite. -/
def FiniteDown (H : Subgroup G) : Prop := ∃ i, Finite (down H H i)

open Classical in
theorem FiniteDown.mono (d : FiniteDown H) (sub : K ≤ H) : FiniteDown K := by
  obtain ⟨i, hi⟩ := d
  exact ⟨i, Finite.of_injective _ (Subgroup.inclusion_injective (down_mono sub sub i))⟩

open Classical in
theorem FiniteDown.virtual (d : FiniteDown H) : Virtual H := by
  obtain ⟨i, hi⟩ := d
  let A := down H H i
  have n : H ≤ Subgroup.normalizer A := normalizes_down H.le_normalizer i
  let f := A.normalizerMonoidHom.comp (Subgroup.inclusion n)
  let N := f.ker.map H.subtype
  have sub : N ≤ H := by rintro x ⟨y, _, rfl⟩; exact y.property
  have fi : f.ker.FiniteIndex := by
    have : Finite (MulAut A) := Finite.of_injective (fun t : MulAut A => (t : A → A))
      (fun a b e => MulEquiv.ext (congrFun e))
    exact Subgroup.finiteIndex_ker f
  refine ⟨N, sub, of_index fi, (nil_iff _).mpr ⟨i + 1,?_⟩⟩
  have c : ⁅N, A⁆ ≤ ⊥ := by
    apply commutator_le.mpr
    rintro x ⟨a, ha, rfl⟩ y hy
    have e : f a = 1 := ha
    have v := congrArg Subtype.val (DFunLike.congr_fun e (⟨y, hy⟩ : A))
    change a.val * y * a.val⁻¹ = y at v
    rw [commutatorElement_def]
    change a.val * y * a.val⁻¹ * y⁻¹ = 1
    rw [v, mul_inv_cancel]
  rw [down, commutator_comm]
  exact le_bot_iff.mp ((commutator_mono le_rfl (down_mono sub sub i)).trans c)

open Classical in
theorem Enough.series [Group.FG H] (e : Enough H K) (sub : K ≤ H) (i : ℕ) :
    Covers (K ⊔ down H H i) H := by
  induction i with
  | zero => exact Covers.of_le le_sup_right
  | succ i ih =>
    cases i with
    | zero =>
      have a : ⁅H, H⁆ ≤ K ⊔ down H H 1 := le_sup_right
      exact (e.mono le_sup_left).covers (sup_le sub (down_le H.le_normalizer _)) a
    | succ i =>
      let A := down H H i
      let D := down H H (i + 1)
      let U := K ⊔ D
      have l : A ≤ H := down_le H.le_normalizer i
      have b : D ≤ H := down_le H.le_normalizer (i + 1)
      have norm : H ≤ Subgroup.normalizer D := normalizes_down H.le_normalizer (i + 1)
      have u : U ≤ H := sup_le sub b
      have d : D ≤ U := le_sup_right
      have n : ⁅D, H⁆ ≤ D := by rw [commutator_comm]; exact comm_closed norm
      have inc : K ⊔ ⁅D, H⁆ ≤ U := sup_le le_sup_left (n.trans d)
      have : Group.FG U := ih.fg u
      have enough : Enough U (K ⊔ ⁅D, H⁆) := by
        intro f test
        have t : ∀ x ∈ ⁅D, H⁆, read f x = 0 := fun _ h =>
          test _ ((le_sup_right : ⁅D, H⁆ ≤ K ⊔ ⁅D, H⁆) h)
        have z : ∀ x ∈ K, read f x = 0 := fun _ h =>
          test _ ((le_sup_left : K ≤ K ⊔ ⁅D, H⁆) h)
        exact Enough.rfl U f (read_zero_sup f le_sup_left d z
          (read_comm_zero (A := A) f l d norm u ih t))
      exact (enough.covers inc (central_der sub b norm)).trans ih

open Classical in
theorem Enough.of_finite_down [Group.FG H] (e : Enough H K) (sub : K ≤ H) (d : FiniteDown H) :
    Covers K H := by
  obtain ⟨i, hi⟩ := d
  have n := normalizes_down H.le_normalizer i
  have := Fintype.ofFinite (down H H i)
  apply Covers.trans _ (e.series sub i)
  refine ⟨Finset.univ.image (fun z : down H H i => z.val),?_⟩
  intro x hx
  obtain ⟨y, hy, k, hk, rfl⟩ := sup_form sub n hx
  exact ⟨y, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, Eq.refl y⟩, by simpa⟩

variable [DecidableEq G] {S T : Finset G} {u L : ℕ}

open Classical in
theorem Relative.rank (vol : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (ts : T ⊆ S ^ L) (d : FiniteDown (gen T)) : PowerRank (gen T) u := by
  have := gen_fg T
  obtain ⟨F, _, sub, sz, e⟩ := vol.detect h s ts
  refine ⟨F, fun _ hx => sub (letter hx), sz,?_⟩
  intro p hp
  apply (e.powers sub p hp).of_finite_down _ d
  apply gen_le.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact (gen T).pow_mem (sub (letter ha)) p

end BGT.Gap
