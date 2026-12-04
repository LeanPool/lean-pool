/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P79.Def

/-! # `T609` — for right FPF rings, right nonsingular ↔ semiprime

The left-handed cores below prove both halves of Faith–Page 3.3 (due to S. Page).
"Semiprime ⟹ nonsingular" is `P73_of_P79_of_P11`.  "Nonsingular ⟹ semiprime" (left-handed,
`P11_of_P79_left_of_P73_left`): let `a R a = 0` and `L = {x | x R a = 0}`, a left ideal; take a
complement `B` of `L` (`B ∩ L = 0`, `L ⊕ B` essential).  If `r R ⊆ B` then each `r s a` lies in
`B ∩ L`, so `r ∈ B ∩ L = 0`: `R/B` is faithful, hence (FPF) a generator, giving
`1 = ∑ⱼ yⱼ cⱼ` with `B cⱼ = 0`.  Then `l(cⱼ a) ⊇ L ⊕ B` is essential, so `cⱼ a = 0` by
nonsingularity, and `a = ∑ⱼ yⱼ cⱼ a = 0`.  (This replaces Faith–Page's garbled last step by an
elementwise trace argument.) -/

@[expose] public section

universe u

namespace DartLean



section FPFSemiprimeNonsingular

variable {R : Type u} [Ring R]

/-- A finite intersection of essential submodules is essential. -/
theorem isEssential_finset_inf {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    (s : Finset ι) (N : ι → Submodule R M) (h : ∀ i, IsEssential (N i)) :
    IsEssential (s.inf N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isEssential_top
  | insert i s _ ih => rw [Finset.inf_insert]; exact essential_inf (h i) ih

/-- Left-handed core: a semiprime left FPF ring is left nonsingular. -/
theorem P73_left_of_P79_left_of_P11 (hfpf : P79.{u}.left R) (hsp : P11 R) :
    P73.left R := by
  intro a hT
  set T : Ideal R := leftAnnihilator {a} with hTdef
  have hTa : ∀ x, x ∈ T ↔ x * a = 0 := fun x => mem_leftAnnihilator_singleton
  -- `K = {k | k R ⊆ T}` and `J = l(K)`
  let Kset : Set R := {k | ∀ s, k * s ∈ T}
  have hK_left : ∀ t k, k ∈ Kset → t * k ∈ Kset := fun t k hk s => by
    rw [mul_assoc]; exact T.smul_mem t (hk s)
  set J : Ideal R := leftAnnihilator Kset with hJdef
  have hJ_right : ∀ x y, x ∈ J → x * y ∈ J := fun x y hx k hk => by
    rw [mul_assoc]; exact hx _ (hK_left y k hk)
  -- `a ∈ J`
  have haJ : a ∈ J := fun k hk => hsp _ fun r => by
    have : k * r * a = 0 := (hTa _).mp (by simpa using hk r)
    have e : a * k * r * (a * k) = a * (k * r * a) * k := by simp only [mul_assoc]
    rw [e, this, mul_zero, zero_mul]
  -- `M = R/T × R/J` is faithful
  have hfaith : FaithfulSMul R ((R ⧸ T) × (R ⧸ J)) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp ?_⟩
    set r := r₁ - r₂
    have h0 : ∀ m : (R ⧸ T) × (R ⧸ J), r • m = 0 := fun m => by rw [sub_smul, h, sub_self]
    have hrK : r ∈ Kset := fun s => by
      have := h0 (Submodule.Quotient.mk s, 0)
      rw [Prod.smul_mk, Prod.mk_eq_zero, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero] at this
      exact this.1
    have hrJ : r ∈ J := by
      have := h0 (0, Submodule.Quotient.mk 1)
      rw [Prod.smul_mk, Prod.mk_eq_zero, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one] at this
      exact this.2
    exact hsp r fun t => by rw [mul_assoc]; exact hrJ _ (hK_left t r hrK)
  obtain ⟨n, g, hg⟩ := hfpf ((R ⧸ T) × (R ⧸ J)) inferInstance hfaith
  obtain ⟨u, hu⟩ := hg 1
  have hlu : ∀ r : R, r • u = 0 → r = 0 := fun r hr => by
    rw [← mul_one r, ← hu, ← smul_eq_mul, ← g.map_smul, hr, map_zero]
  -- `L = ⋂ⱼ l((u j).1)` is essential
  let N : Fin n → Submodule R R := fun j =>
    LinearMap.ker (LinearMap.toSpanSingleton R (R ⧸ T) (u j).1)
  have hN : ∀ j, IsEssential (N j) := fun j => by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective T (u j).1
    have : N j = Submodule.comap (LinearMap.toSpanSingleton R R y) T := by
      ext r
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← hy, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
    rw [this]
    exact essential_comap _ hT
  have hL := isEssential_finset_inf Finset.univ N hN
  have hJbot : J = ⊥ := by
    by_contra hJ
    refine hL J hJ (eq_bot_iff.mpr fun r ⟨hrL, hrJ⟩ => ?_)
    rw [Submodule.mem_bot]
    refine hlu r (funext fun j => Prod.ext ?_ ?_)
    · have : r ∈ N j := (Finset.inf_le (f := N) (Finset.mem_univ j)) hrL
      exact this
    · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective J (u j).2
      change r • (u j).2 = 0
      rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hJ_right r y hrJ
  rw [hJbot] at haJ
  exact (Submodule.mem_bot R).mp haJ

/-- *FPF ∧ semiprime ⟹ nonsingular*, both sides (generalizes C. Faith, *Algebra II: Ring Theory*,
Grundlehren 191 (1976), Exercise 24.25A, from prime to semiprime). -/
theorem P73_of_P79_of_P11 : (P79.{u}.right R ∧ P11 R → P73.right R) ∧
    (P79.{u}.left R ∧ P11 R → P73.left R) :=
  ⟨fun h => P73_left_of_P79_left_of_P11 h.1 (P11.symmetric h.2),
    fun h => P73_left_of_P79_left_of_P11 h.1 h.2⟩

end FPFSemiprimeNonsingular

variable {R : Type u} [Ring R]

/-- Left-handed core of the converse half of Faith–Page 3.3: *left FPF ∧ left nonsingular ⟹
semiprime*. -/
theorem P11_of_P79_left_of_P73_left (hfpf : P79.{u}.left R) (hns : P73.left R) :
    P11 R := by
  classical
  intro a ha
  -- `L = {x | x R a = 0}`
  let L : Ideal R :=
    { carrier := {x | ∀ s, x * s * a = 0}
      add_mem' := fun {x y} hx hy s => by rw [add_mul, add_mul, hx s, hy s, add_zero]
      zero_mem' := fun s => by rw [zero_mul, zero_mul]
      smul_mem' := fun t x hx s => by rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc x, hx s,
        mul_zero] }
  obtain ⟨B, hdisj, hess⟩ := exists_disjoint_sup_essential L
  have hBL : ∀ x, x ∈ B → x ∈ L → x = 0 := fun x hB hL' =>
    (Submodule.mem_bot R).mp (hdisj.le_bot ⟨hL', hB⟩)
  -- `R/B` is faithful
  have hfaith : FaithfulSMul R (R ⧸ B) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp ?_⟩
    set r := r₁ - r₂
    have hrB : ∀ s, r * s ∈ B := fun s => by
      have := congrArg (· - r₂ • Submodule.Quotient.mk (p := B) s) (h (Submodule.Quotient.mk s))
      simp only [sub_self, ← sub_smul] at this
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
      exact this
    have hrL : r ∈ L := fun s => by
      refine hBL _ ?_ ?_
      · rw [mul_assoc]; exact hrB _
      · intro t
        rw [mul_assoc (r * s), mul_assoc (r * s), ha t, mul_zero]
    exact hBL r (by simpa using hrB 1) hrL
  have : Module.Finite R (R ⧸ B) := Module.Finite.of_surjective B.mkQ B.mkQ_surjective
  obtain ⟨n, f, hf⟩ := hfpf (R ⧸ B) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  choose y hy using fun j => Submodule.Quotient.mk_surjective B (v j)
  set e : Fin n → (Fin n → R ⧸ B) := fun j => Pi.single j (Submodule.Quotient.mk 1)
  have hvsum : v = ∑ j, y j • e j := by
    ext j : 1
    simp [e, Pi.single_apply, ← Submodule.Quotient.mk_smul, hy]
  have h1 : (1 : R) = ∑ j, y j * f (e j) := by
    rw [← hv, hvsum, map_sum]
    simp [map_smul]
  have hBc : ∀ j, ∀ b ∈ B, b * f (e j) = 0 := fun j b hb => by
    rw [← smul_eq_mul, ← map_smul]
    have : b • e j = 0 := by
      have h0 : b • (Submodule.Quotient.mk 1 : R ⧸ B) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero B).mpr hb]
      simp only [e, ← Pi.single_smul, h0, Pi.single_zero]
    rw [this, map_zero]
  have hca : ∀ j, f (e j) * a = 0 := fun j => by
    refine hns _ (IsEssential.mono ?_ hess)
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [mem_leftAnnihilator_singleton, ← mul_assoc]; exact hx _
    · rw [mem_leftAnnihilator_singleton, ← mul_assoc, hBc j x hx, zero_mul]
  calc a = (∑ j, y j * f (e j)) * a := by rw [← h1, one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [mul_assoc, hca j, mul_zero]

/-- DART `LOG_000609`: *"ring is finitely pseudo-Frobenius on the right AND ring is nonsingular
on the right `<==>` ring is finitely pseudo-Frobenius on the right AND ring is semiprime."*

**Citation.** `CITE_000718` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Theorem 3.3.

**Sides.** Every one-sided atom carries side `3`; the mirror is `T609_left`. -/
@[dart_ring_theorem]
theorem T609 : P79.{u}.right R ∧ P73.right R ↔ P79.{u}.right R ∧ P11 R :=
  ⟨fun ⟨hfpf, hns⟩ => ⟨hfpf, (SymmetricRingProperty.symmetric_iff R P11).mpr
      (P11_of_P79_left_of_P73_left (R := Rᵐᵒᵖ) hfpf hns)⟩,
    fun ⟨hfpf, hsp⟩ => ⟨hfpf, P73_of_P79_of_P11.1 ⟨hfpf, hsp⟩⟩⟩

/-- The mirror of `T609` (left side). -/
theorem T609_left : P79.{u}.left R ∧ P73.left R ↔ P79.{u}.left R ∧ P11 R :=
  ⟨fun ⟨hfpf, hns⟩ => ⟨hfpf, P11_of_P79_left_of_P73_left hfpf hns⟩,
    fun ⟨hfpf, hsp⟩ => ⟨hfpf, P73_of_P79_of_P11.2 ⟨hfpf, hsp⟩⟩⟩

end DartLean
