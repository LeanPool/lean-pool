/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.TorsionStatement
public import LeanPool.EffectiveBGT.SubgroupGlobal

/-! # Torsion in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT
open Global Local.Paths Finset
open scoped Pointwise

variable {G : Type} [Group G] {A : Finset G} {K : ℝ} {a : ℝ} {n : ℕ}

namespace Local.Paths.Regular

open Classical in
/-- A short return to the identity forces every regular coordinate to vanish. -/
theorem torsion_kernel (h : (Global.total G).Covered K A) (R : Regular (Global.total G) A K)
    {x : G} (hx : x ∈ R.inner a) (hn : 0 < n) (short : (n : ℝ) * a ≤ 1 / 2)
    (period : x ^ n = 1) : x ∈ R.inner 0 := by
  have ha := (R.nn (R.near h hx)).trans hx.2
  have run : Run (Global.total G) (R.inner 1) x n := by
    intro i _ hi
    have le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ha).trans short
    have m : ∀ y ∈ List.replicate i x, y ∈ R.inner a := by
      intro y hy
      exact (List.eq_of_mem_replicate hy).symm ▸ hx
    have f := R.product h ha _ m (by rw [List.length_replicate]; linarith)
    exact ⟨_, R.mono (by rw [List.length_replicate]; linarith) f.2, f.1⟩
  have hw : x ∈ R.inner 1 := by
    obtain ⟨z, hz, p⟩ := run 1 le_rfl hn
    exact p.single _ ▸ hz
  have eq : (Global.total G).val (List.replicate n x) = (Global.total G).e := by
    rw [product_val (Global.product _), List.prod_replicate, period]
    rfl
  have small : R.t x ≤ R.t x / 1000000 := by
    apply R.sup (by have := R.nn (R.near h hx); positivity)
    intro i
    have l := R.power_linear h zero_le_one hw run i
    rw [eq, R.zero_v h, zero_sub, abs_neg, abs_mul, Nat.abs_cast, mul_one] at l
    exact le_of_mul_le_mul_left l (by positivity)
  exact ⟨hx.1, by linarith⟩

end Local.Paths.Regular

variable [DecidableEq G] {Y P B : Finset G}

open Classical in
theorem Global.coset_packing (H : Subgroup G) (eq : (P : Set G) = H)
    (sub : Y ⊆ A) (incl : B ⊆ A ^ 4)
    (close : ∀ x ∈ Y, ∀ y ∈ Y, ∀ u ∈ B, ∀ v ∈ B, x * u = y * v → x⁻¹ * y ∈ H) :
    let T := Y.image (QuotientGroup.mk (s := H))
    Y.card ≤ T.card * P.card ∧ T.card * B.card ≤ (A ^ 5).card := by
  let T := Y.image (QuotientGroup.mk (s := H))
  have reps (t : ↥T) : ∃ x ∈ Y, (QuotientGroup.mk x : G ⧸ H) = t.val :=
    mem_image.mp t.property
  choose r mem val using reps
  constructor
  · have into : Y ⊆ (T.attach.image r) * P := by
      intro x hx
      let t : ↥T := ⟨_, mem_image_of_mem _ hx⟩
      have e : (r t)⁻¹ * x ∈ (H : Set G) := QuotientGroup.eq.mp (val t)
      rw [← eq] at e
      exact Finset.mem_mul.mpr ⟨_, mem_image_of_mem r (mem_attach _ t), _, e, mul_inv_cancel_left
          _ _⟩
    exact (card_le_card into).trans (card_mul_le.trans
      (Nat.mul_le_mul_right _ (card_image_le.trans card_attach.le)))
  let f : ↥T × ↥B → ↥(A ^ 5) := fun p => ⟨r p.1 * p.2.val, by
    rw [pow_succ' A 4]; exact mul_mem_mul (sub (mem _)) (incl p.2.property)⟩
  have inj : Function.Injective f := by
    rintro ⟨s, u⟩ ⟨t, v⟩ e
    have w : r s * u.val = r t * v.val := congrArg Subtype.val e
    have st : s = t := by
      apply Subtype.ext
      rw [← val, ← val]
      exact QuotientGroup.eq.mpr (close _ (mem s) _ (mem t) _ u.property _ v.property w)
    subst t
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel w))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

open Classical in
theorem boundedTorsion : BoundedTorsion := by
  intro K hK k G gr dec A one inv cover
  obtain ⟨X, s, cx, cov⟩ := cover
  have h : (Global.total G).Covered K A := by
    refine ⟨⟨one, inv⟩, fun w _ => ⟨_, Global.product w⟩,
      .inl ⟨Local.branch_real K, X,?_, cx,?_⟩⟩
    · rw [Global.power]; exact s
    rw [sq] at cov
    intro x hx
    exact Finset.mem_mul.mp (cov (Finset.mem_mul.mpr hx))
  obtain ⟨R⟩ := regular_exists hK h
  let D := R.quotientData h
  let H := Global.Window.kernel D
  have eq : (D.H : Set G) = H := rfl
  have four {a : ℝ} {x} (hx : x ∈ R.inner a) : x ∈ A ^ 4 := by
    have := hx.1.1
    rwa [Global.power] at this
  refine ⟨H, D.H, eq, ⟨1, D.groupH.1.1⟩, fun _ m => four (D.inW m),
    (Global.total G).subgroup_coset _ D.groupH,?_⟩
  intro N Y sub tors M
  let j := Nat.clog 2 N
  let a := (1 / 1000 : ℝ) / 2 ^ j
  let B := R.ballFin h a
  have pos : 0 < a := by unfold a; positivity
  have sm : a ≤ 1 / 1000 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have ne : B.Nonempty := ⟨1, (R.mem_ballFin h).mpr (R.unit h (by positivity))⟩
  have incl : B ⊆ A ^ 4 := fun _ m => four ((R.mem_ballFin h).mp m)
  have close : ∀ x ∈ Y, ∀ y ∈ Y, ∀ u ∈ B, ∀ v ∈ B, x * u = y * v → x⁻¹ * y ∈ H := by
    intro x hx y hy u hu v hv e
    obtain ⟨n, hn, le, p⟩ := tors _ hx _ hy
    have w : x⁻¹ * y = u * v⁻¹ := by rw [← mul_inv_eq_iff_eq_mul.mpr e]; group
    have mem : x⁻¹ * y ∈ R.inner a := by
      rw [w]
      exact R.combine h ((R.mem_ballFin h).mp hu) (R.inverse h ((R.mem_ballFin h).mp hv))
        rfl (by nlinarith) (by linarith)
    have sh : (n : ℝ) * a ≤ 1 / 2 := by
      have l : (n : ℝ) ≤ 2 ^ j := by exact_mod_cast le.trans (Nat.le_pow_clog (by decide : 1 < 2) N)
      apply (mul_le_mul_of_nonneg_right l pos.le).trans
      unfold a
      rw [mul_div_cancel₀ _ (by positivity)]
      norm_num
    exact (Set.Finite.mem_toFinset _).mpr (R.torsion_kernel h mem hn sh p)
  obtain ⟨small, pack⟩ := Global.coset_packing H eq sub incl close
  suffices count : (Y.image (QuotientGroup.mk (s := H))).card ≤ M from
    ⟨small.trans (Nat.mul_le_mul_right _ count), count⟩
  have big := R.covered_density h (R.packing h hK) j (le_refl a)
    (F := B) (fun _ m => (R.mem_ballFin h).mpr m)
  have hp : packingCount K ≤ 2 ^ (k ^ explicitPackingExponent) := packingCount_le K
  have xc : X.card ≤ k := (Nat.cast_le.mp (cx.trans (Nat.le_ceil K))).trans (le_max_right _ _)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  apply pack.trans
  apply (Global.growth_bound cov 4).trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left xc 4) big).trans
  unfold M
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  rw [pow_mul, pow_succ']
  exact Nat.mul_le_mul ((density_le_packing _).trans hp) (Nat.pow_le_pow_left hp _)

end BGT
