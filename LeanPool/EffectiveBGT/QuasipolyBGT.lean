/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyBGTStatement
public import LeanPool.EffectiveBGT.QuasipolyGlobalStatement
public import LeanPool.EffectiveBGT.QuasipolyCost
public import LeanPool.EffectiveBGT.LongRoot
public import LeanPool.EffectiveBGT.GlobalSeries

/-! Local quasipolynomial progression structure, and a global
finite-by-nilpotent subgroup meeting the set in few left cosets. -/

@[expose] public noncomputable section
namespace BGT
open Finset Root
open scoped Pointwise


open Classical in
theorem theorem11Quasipoly : Theorem11Quasipoly := by
  intro K _ k u G L A approx
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := approx.covered
  obtain ⟨P, r, c, ne, sub, sz, cover, rk, cc, wide⟩ := window_box h lo lim
  exact ⟨P, r, r, c, ne, sub, sz A (fun _ hx =>
    Local.pad h (Local.letter hx h) (by decide) (by decide)), cover, rk, rk, cc, wide.normal⟩

namespace Root
variable {G : Type} [Group G] [DecidableEq G] {A P : Finset G} {r : ℕ} {c : ℝ}

open Classical in
theorem cosets_mul (U : Subgroup G) (inside : (P : Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A * P).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    mem_image.mp x.property
  choose v hv eq using reps
  let f : ↥T × ↥P → ↥(A * P) := fun x => ⟨_, mul_mem_mul (hv x.1) x.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, w⟩ h
    have e : v x * u.val = v y * w.val := congrArg Subtype.val h
    have q : x = y := by
      apply Subtype.ext
      rw [← eq, ← eq, ← QuotientGroup.mk_mul_of_mem (v x) (inside u.property), e,
        QuotientGroup.mk_mul_of_mem _ (inside w.property)]
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

open Classical in
omit [DecidableEq G] in
theorem Wide.series (w : Wide (Global.total G) P r c) (U : Subgroup G)
    (eq : Subgroup.closure (P : Set G) = U) :
    ∃ (I : Subgroup U) (_ : I.Normal), Finite I ∧ (I.map U.subtype : Set G) ⊆ P ∧
      Subgroup.upperCentralSeries (U ⧸ I) r = ⊤ ∧
      ∃ g : Fin r → (U ⧸ I), Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨Q, D, B, _, mem, u, N, box, wide, tri⟩ := w
  exact Global.Window.structure_of_box eq mem box wide tri

end Root

open Classical in
theorem corollary12Quasipoly : Corollary12Quasipoly := by
  intro K _ k u G inst dec A one sym cover
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := global_covered one sym cover
  obtain ⟨P, r, c, ne, sub, sz, ⟨X, xs, xc, cov⟩, rk, _, w⟩ := window_box h lo lim
  rw [Global.power] at sub
  have inside : P ⊆ A ^ 4 := sub
  let U := Subgroup.closure (P : Set G)
  obtain ⟨I, hn, fin, sm, series, g, gen⟩ := w.series U rfl
  let : Group.IsNilpotent (U ⧸ I) := ⟨r, series⟩
  have large := sz A (fun _ hx => Local.pad h (Local.letter hx h) (by decide) (by decide))
  refine ⟨U, I, hn, P, fin, Global.virtually I inferInstance, sm, inside, rfl, large,
    ⟨X, xs, xc, fun _ hx => mem_mul.mpr (cov hx)⟩,
    ⟨inferInstance, (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series).trans rk⟩,
    ⟨univ.image g,?_,?_⟩,?_⟩
  · exact card_image_le.trans (by simpa only [card_univ, Fintype.card_fin] using rk)
  · simpa only [coe_image, coe_univ, Set.image_univ] using gen
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  apply (cosets_mul U (P := P) Subgroup.subset_closure).trans
  apply sz
  rw [Global.power]
  have sub5 : A * P ⊆ A ^ 5 := by
    rw [pow_succ' A 4]
    exact mul_subset_mul (Subset.refl _) inside
  exact sub5.trans (pow_subset_pow_right one (by decide))

end BGT
