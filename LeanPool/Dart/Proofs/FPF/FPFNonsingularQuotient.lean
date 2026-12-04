/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Localization.MaximalQuotientRingNonsingular
public import LeanPool.Dart.Proofs.RingProperties.P79.Def

/-! # FPF nonsingular rings and the maximal quotient ring (Faith–Page, Chapter 3)

For a left nonsingular, left FPF ring `B` with `Q = Qˡ_max(B)` (`MaxLeftQuotientRing B`):

* `FPFQ.exists_ne_zero_eq_mul` — for every idempotent `0 ≠ e ∈ Q` there is `0 ≠ y ∈ B` with
  `y = e y` in `Q`, i.e. `eQ ∩ B ≠ 0` on the "wrong" side (Page's step "`Re ∩ R ≠ 0`" in
  C. Faith and S. Page, *FPF Ring Theory*, LMS LN 88 (1984), proof of Theorem 3.6, mirrored).
  Equivalently `Hom_B(Be, B) ≠ 0`.  Proof: with `A = ann_B(Be)` (two-sided) and `K` a left
  complement of `A`, the cyclic-plus-`Be` module `Be × B/K` is faithful and finitely generated,
  hence a generator; every map `B/K → B` sends into `r(K)`, and `r(K) · e = 0` because
  `(A ⊕ K) r(K) e ⊆ A e = 0` with `A ⊕ K` essential (nonsingularity).  So if every map `Be → B`
  vanished, `e = 1 · e = 0`.  (This replaces Page's appeal to Corollary 3.3B / trace ideals.)
* `FPFQ.isLeftNonsingular_op` — **Faith–Page Theorem 3.6 (Page 1982)**, left-handed: a left
  nonsingular left FPF ring is right nonsingular.
-/

@[expose] public section



namespace DartLean

universe u

namespace FPFQ

open MaxLeftQuotientRing MulOpposite

variable {B : Type u} [Ring B]

/-- Over a left nonsingular ring, an element of `Qˡ_max(B)` killed on the left by an essential
left ideal of `B` vanishes. -/
theorem eq_zero_of_isEssential (hns : IsLeftNonsingular B) {L : Submodule B B}
    (hL : IsEssential L) {q : MaxLeftQuotientRing B} (h : ∀ l ∈ L, ofRing l * q = 0) : q = 0 :=
  eq_zero_of_forall_ofRing_mul_eq_zero (isDenseLeftIdeal_of_isEssential hns hL) h

/-- `ann_B(Be) = {a | a B e = 0}` as a left ideal (it is two-sided). -/
def annE (e : MaxLeftQuotientRing B) : Submodule B B where
  carrier := {a | ∀ b, ofRing (a * b) * e = 0}
  zero_mem' := fun b => by simp
  add_mem' := fun {a a'} ha ha' b => by rw [add_mul, map_add, add_mul, ha b, ha' b, add_zero]
  smul_mem' := fun r a ha b => by
    rw [smul_eq_mul, mul_assoc, map_mul, mul_assoc, ha b, mul_zero]

/-- For a left complement `K` of `ann_B(Be)` and any `h : B/K → B`, `h(z) · e = 0`. -/
theorem ofRing_map_mul_eq_zero (hns : IsLeftNonsingular B) (e : MaxLeftQuotientRing B)
    {K : Submodule B B} (hess : IsEssential (annE e ⊔ K)) (h : (B ⧸ K) →ₗ[B] B) (z : B ⧸ K) :
    ofRing (h z) * e = 0 := by
  set c := h (Submodule.Quotient.mk 1)
  have hKc : ∀ k ∈ K, k * c = 0 := fun k hk => by
    rw [← smul_eq_mul, ← h.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero K).2 hk, map_zero]
  have hce : ofRing c * e = 0 := by
    refine eq_zero_of_isEssential hns hess fun l hl => ?_
    obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.1 hl
    rw [← mul_assoc, ← map_mul, add_mul, map_add, add_mul, ha c, hKc k hk, map_zero, zero_mul,
      add_zero]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K z
  have : h (Submodule.Quotient.mk x) = x * c := by
    rw [← smul_eq_mul, ← h.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [this, map_mul, mul_assoc, hce, mul_zero]

/-- **`Be ∩ B ≠ 0` on the left of `e`** (Faith–Page, proof of Thm 3.6, mirrored): over a left
nonsingular left FPF ring, every idempotent `0 ≠ e ∈ Qˡ_max(B)` has some `0 ≠ y ∈ B` with
`y = e y`. -/
theorem exists_ne_zero_eq_mul (hns : IsLeftNonsingular B) (hfpf : P79.{u}.left B)
    {e : MaxLeftQuotientRing B} (he : e * e = e) (he0 : e ≠ 0) :
    ∃ y : B, y ≠ 0 ∧ ofRing y = e * ofRing y := by
  classical
  let : Module B (MaxLeftQuotientRing B) := (ofRing : B →+* MaxLeftQuotientRing B).toModule
  have hsmul : ∀ (b : B) (q : MaxLeftQuotientRing B), b • q = ofRing b * q := fun _ _ => rfl
  set M₁ : Submodule B (MaxLeftQuotientRing B) := Submodule.span B {e}
  have heM : e ∈ M₁ := Submodule.subset_span rfl
  set A := annE e
  obtain ⟨K, hAK, hAKess⟩ := exists_disjoint_sup_essential A
  -- the module `Be × B/K` is faithful
  have hfaith : FaithfulSMul B (M₁ × (B ⧸ K)) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.1 ?_⟩
    have h0 : ∀ m : M₁ × (B ⧸ K), (r₁ - r₂) • m = 0 := fun m => by
      have := h m; rw [← sub_eq_zero] at this; exact (sub_smul r₁ r₂ m).trans this
    have hA : r₁ - r₂ ∈ A := fun b => by
      have := congrArg (fun m : M₁ × (B ⧸ K) => (m.1 : MaxLeftQuotientRing B))
        (h0 (b • ⟨e, heM⟩, 0))
      simpa [hsmul, mul_assoc] using this
    have hK : r₁ - r₂ ∈ K := by
      have := congrArg Prod.snd (h0 (0, Submodule.Quotient.mk 1))
      simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        Prod.snd_zero, Submodule.Quotient.mk_eq_zero] at this
      exact this
    exact (Submodule.disjoint_def.1 hAK _ hA hK)
  have hfin : Module.Finite B (M₁ × (B ⧸ K)) := by
    have : Module.Finite B M₁ := Module.Finite.iff_fg.2 (Submodule.fg_span_singleton e)
    infer_instance
  obtain ⟨n, g, hg⟩ := hfpf (M₁ × (B ⧸ K)) hfin hfaith
  obtain ⟨u, hu⟩ := hg 1
  by_contra hne
  push Not at hne
  -- every map `Be → B` vanishes
  have hzero : ∀ (h : M₁ →ₗ[B] B) (m : M₁), h m = 0 := by
    intro h m
    set y := h ⟨e, heM⟩
    have hy : ofRing y = e * ofRing y := by
      obtain ⟨f, hf⟩ := mk_surjective e
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_ofRing_mul_eq_zero f.dense fun d hd => ?_
      have hde : ofRing d * e = ofRing (f.toFun d) := by rw [← hf]; exact ofRing_mul_mk f hd
      have hel : (d • (⟨e, heM⟩ : M₁)) = (f.toFun d) • ⟨e, heM⟩ := by
        apply Subtype.ext
        change ofRing d * e = ofRing (f.toFun d) * e
        rw [← hde, mul_assoc, he]
      have hdy : d * y = f.toFun d * y := by
        rw [← smul_eq_mul, ← h.map_smul, hel, h.map_smul, smul_eq_mul]
      rw [mul_sub, ← mul_assoc, hde, ← map_mul, ← map_mul, hdy, sub_self]
    have hy0 : y = 0 := by
      by_contra hy0
      exact hne y hy0 hy
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 m.property
    have : m = b • ⟨e, heM⟩ := Subtype.ext hb.symm
    rw [this, h.map_smul, show h ⟨e, heM⟩ = 0 from hy0, smul_zero]
  -- hence `e = 1 · e = 0`
  apply he0
  have hu' : g u = ∑ j, (g ∘ₗ LinearMap.single B (fun _ => M₁ × (B ⧸ K)) j ∘ₗ
      LinearMap.inl B M₁ (B ⧸ K)) (u j).1 + ∑ j, (g ∘ₗ LinearMap.single B
      (fun _ => M₁ × (B ⧸ K)) j ∘ₗ LinearMap.inr B M₁ (B ⧸ K)) (u j).2 := by
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, ← Pi.single_add, Prod.mk_add_mk,
      add_zero, zero_add]
  rw [hu] at hu'
  simp only [hzero, Finset.sum_const_zero, zero_add] at hu'
  calc e = ofRing 1 * e := by rw [map_one, one_mul]
    _ = 0 := by
      rw [hu', map_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ => ofRing_map_mul_eq_zero hns e hAKess _ _

/-- **Faith–Page, *FPF Ring Theory*, Theorem 3.6 (Page 1982)**, left-handed: a left
nonsingular left FPF ring is right nonsingular. -/
theorem isLeftNonsingular_op (hns : IsLeftNonsingular B) (hfpf : P79.{u}.left B) :
    IsLeftNonsingular Bᵐᵒᵖ := by
  intro x hx
  by_contra hx0
  set x0 := unop x
  have hx00 : x0 ≠ 0 := fun h => hx0 (by simpa [x0] using congrArg op h)
  obtain ⟨q, hq⟩ := MaxLeftQuotientRing.isVonNeumannRegular hns (ofRing x0)
  set e := q * ofRing x0
  have he : e * e = e := by
    change q * ofRing x0 * (q * ofRing x0) = q * ofRing x0
    conv_rhs => rw [hq]
    simp only [mul_assoc]
  have he0 : e ≠ 0 := fun h => hx00 (ofRing_injective (by
    rw [map_zero, hq, mul_assoc]; exact (congrArg (ofRing x0 * ·) h).trans (mul_zero _)))
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_eq_mul hns hfpf he he0
  have hspan : Submodule.span Bᵐᵒᵖ {op y} ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun h => hy0 (op_injective (by simpa using h))
  obtain ⟨z, ⟨hzx, hzy⟩, hz0⟩ := Submodule.ne_bot_iff _ |>.1 (hx _ hspan)
  replace hzx : z * x = 0 := mem_leftAnnihilator_singleton.1 hzx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hzy
  apply hz0
  have h1 : x0 * (y * unop c) = 0 := by
    have := congrArg unop hzx
    simpa [x0, mul_assoc] using this
  have h2 : y * unop c = 0 := ofRing_injective (by
    rw [map_mul, hy, map_zero]
    change q * ofRing x0 * ofRing y * ofRing (unop c) = 0
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, h1, map_zero, mul_zero])
  apply unop_injective
  simpa using h2

end FPFQ

end DartLean
