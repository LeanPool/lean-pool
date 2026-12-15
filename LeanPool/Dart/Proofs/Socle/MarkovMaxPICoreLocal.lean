/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPILocal
public import LeanPool.Dart.Proofs.RingTheorems.T94
public import LeanPool.Dart.Proofs.RingTheorems.T104
public import LeanPool.Dart.Proofs.RingTheorems.T390

/-! # Markov's localization at a maximal ideal of a von Neumann regular centre

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242,
Lemma 2.3: when the centre `C` of `R` is von Neumann regular, the localization of `R` at a
maximal ideal `𝔪` of `C` is `R ⧸ 𝔪R`.  Here `𝔪R` is `locIdeal 𝔪`, described elementwise as
`{x | e x = x for some idempotent e ∈ 𝔪}`.

* `P148_left_of_local` / `P45_of_local` — **globalization**: if every `R ⧸ 𝔪R` is a left
  max ring (resp. every `a` has `aᵏ - aᵏ⁺¹y ∈ 𝔪R`), then so is `R` (resp. `R` is strongly
  π-regular; compactness through the ideal `{c | ∃ k y, aᵏc = aᵏ⁺¹y}` of `C`).
* `isArtinianRing_quotient_of_coords` — the "Azumaya" case of Markov's Lemma 2.4 without
  Artin–Procesi: if `c ∉ 𝔪` has *central coordinates* `c s = ∑ φᵢ(s) vᵢ` (`φᵢ` central), then
  `R ⧸ 𝔪R` is spanned by the `vᵢ` over the field `C ⧸ 𝔪`, hence Artinian.
-/

@[expose] public section



universe u v

namespace DartLean

namespace MarkovMaxPICore

open MarkovMaxPI

variable {R : Type u} [Ring R]

section loc

variable (m : Ideal (Subring.center R))

theorem center_comm (e : Subring.center R) (r : R) : (e : R) * r = r * e :=
  (Subring.mem_center_iff.mp e.property r).symm

/-- `e₁ ∨ e₂` fixes what `e₁` fixes. -/
theorem join_mul_left {e₁ e₂ : Subring.center R} {x : R} (h : (e₁ : R) * x = x) :
    ((e₁ + e₂ - e₁ * e₂ : Subring.center R) : R) * x = x := by
  have hc := center_comm e₁ (e₂ : R)
  calc ((e₁ + e₂ - e₁ * e₂ : Subring.center R) : R) * x
      = e₁ * x + e₂ * x - e₂ * (e₁ * x) := by push_cast; rw [hc]; noncomm_ring
    _ = x := by rw [h]; abel

/-- `e₁ ∨ e₂` fixes what `e₂` fixes. -/
theorem join_mul_right {e₁ e₂ : Subring.center R} {x : R} (h : (e₂ : R) * x = x) :
    ((e₁ + e₂ - e₁ * e₂ : Subring.center R) : R) * x = x := by
  calc ((e₁ + e₂ - e₁ * e₂ : Subring.center R) : R) * x
      = e₁ * x + e₂ * x - e₁ * (e₂ * x) := by push_cast; noncomm_ring
    _ = x := by rw [h]; abel

theorem join_idem {e₁ e₂ : Subring.center R} (h₁ : e₁ * e₁ = e₁) (h₂ : e₂ * e₂ = e₂) :
    (e₁ + e₂ - e₁ * e₂) * (e₁ + e₂ - e₁ * e₂) = e₁ + e₂ - e₁ * e₂ := by
  linear_combination (1 + e₂ * e₂ - 2 * e₂) * h₁ + (1 - e₁) * h₂

theorem join_mem {e₁ e₂ : Subring.center R} (h₁ : e₁ ∈ m) (h₂ : e₂ ∈ m) :
    e₁ + e₂ - e₁ * e₂ ∈ m :=
  m.sub_mem (m.add_mem h₁ h₂) (m.mul_mem_right e₂ h₁)

/-- `𝔪R`, as the set of elements fixed by some idempotent of `𝔪`. -/
def locIdeal : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∃ e ∈ m, e * e = e ∧ (e : R) * x = x}
    ⟨0, m.zero_mem, by simp, by simp⟩
    (by
      rintro x y ⟨e₁, he₁, hi₁, hx⟩ ⟨e₂, he₂, hi₂, hy⟩
      exact ⟨_, join_mem m he₁ he₂, join_idem hi₁ hi₂, by
        rw [mul_add, join_mul_left hx, join_mul_right hy]⟩)
    (by
      rintro x ⟨e, he, hi, hx⟩
      exact ⟨e, he, hi, by rw [mul_neg, hx]⟩)
    (by
      rintro x y ⟨e, he, hi, hy⟩
      exact ⟨e, he, hi, by rw [← mul_assoc, center_comm, mul_assoc, hy]⟩)
    (by
      rintro x y ⟨e, he, hi, hx⟩
      exact ⟨e, he, hi, by rw [← mul_assoc, hx]⟩)

variable {m}

theorem mem_locIdeal {x : R} : x ∈ locIdeal m ↔ ∃ e ∈ m, e * e = e ∧ (e : R) * x = x := by
  simp [locIdeal, TwoSidedIdeal.mem_mk']

theorem coe_mem_locIdeal (hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c)
    {c : Subring.center R} (hc : c ∈ m) : (c : R) ∈ locIdeal m := by
  obtain ⟨z, hz⟩ := hreg c
  refine mem_locIdeal.mpr ⟨c * z, m.mul_mem_right z hc, ?_, ?_⟩
  · calc c * z * (c * z) = c * z * c * z := by ring
      _ = c * z := by rw [hz]
  · have : (c * z * c : Subring.center R) = c := hz
    calc ((c * z : Subring.center R) : R) * c = ((c * z * c : Subring.center R) : R) := by
          push_cast; rfl
      _ = c := by rw [this]

/-- Finitely many elements of `𝔪R` share one idempotent of `𝔪`. -/
theorem exists_idem_of_finite {S : Set R} (hS : S.Finite) (hSL : ∀ x ∈ S, x ∈ locIdeal m) :
    ∃ e ∈ m, e * e = e ∧ ∀ x ∈ S, (e : R) * x = x := by
  classical
  obtain ⟨T, rfl⟩ := hS.exists_finset_coe
  clear hS
  induction T using Finset.induction_on with
  | empty => exact ⟨0, m.zero_mem, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨e₁, he₁, hi₁, hT⟩ := ih fun x hx => hSL x (by simp [Finset.mem_coe.mp hx])
    obtain ⟨e₂, he₂, hi₂, ha⟩ := mem_locIdeal.mp (hSL a (by simp))
    refine ⟨_, join_mem m he₁ he₂, join_idem hi₁ hi₂, fun x hx => ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact join_mul_right ha
    · exact join_mul_left (hT x hx)

end loc

/-! ### Globalization -/

/-- An `R`-module killed by a two-sided ideal `I` with `R ⧸ I` left max has a maximal
submodule (the second half of `MarkovMaxPI.P148_left_of_quotient_of_isLeftTNilpotent`). -/
theorem exists_isCoatom_of_torsion (I : Ideal R) [I.IsTwoSided] (hq : P148.left (R ⧸ I))
    (N : Type u) [AddCommGroup N] [Module R N] [Nontrivial N]
    (htors : Module.IsTorsionBySet R N (I : Set R)) : ∃ P : Submodule R N, IsCoatom P := by
  dsimp only [P148, RingProperty.left] at hq
  let _ := htors.module
  obtain ⟨P, hP⟩ := hq N inferInstance
  let e := Submodule.orderIsoMapComapOfBijective htors.semilinearMap Function.bijective_id
  exact ⟨e.symm P, (e.symm.isCoatom_iff P).mpr hP⟩

/-- **Globalization of the max property** over a von Neumann regular centre. -/
theorem P148_left_of_local (hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c)
    (h : ∀ m : Ideal (Subring.center R), m.IsMaximal →
      P148.left (R ⧸ (locIdeal m).asIdeal)) : P148.left R := by
  dsimp only [P148, RingProperty.left]
  intro M _ _ hnt
  obtain ⟨m, hm, hne⟩ := exists_isMaximal_centerSmul_ne_top hreg (M := M)
  set N := centerSmul m M
  have hnt' : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hne
  have htors : Module.IsTorsionBySet R (M ⧸ N) ((locIdeal m).asIdeal : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    obtain ⟨e, he, -, her⟩ := mem_locIdeal.mp ((TwoSidedIdeal.mem_asIdeal).mp hr)
    have : r • y = e • (r • y) := by rw [Subring.smul_def, smul_smul, her]
    rw [this]
    exact Submodule.subset_span ⟨e, he, r • y, rfl⟩
  obtain ⟨P, hP⟩ := exists_isCoatom_of_torsion _ (h m hm) (M ⧸ N) htors
  have : IsSimpleModule R ((M ⧸ N) ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
  exact ⟨LinearMap.ker (P.mkQ ∘ₗ N.mkQ),
    LinearMap.isCoatom_ker_of_surjective (P.mkQ_surjective.comp N.mkQ_surjective)⟩

/-- **Globalization of strong π-regularity** over a von Neumann regular centre. -/
theorem P45_of_local
    (h : ∀ m : Ideal (Subring.center R), m.IsMaximal →
      ∀ a : R, ∃ (k : ℕ) (y : R), a ^ k - a ^ (k + 1) * y ∈ locIdeal m) : P45 R := by
  intro a
  let J : Ideal (Subring.center R) :=
    { carrier := {c | ∃ (k : ℕ) (y : R), a ^ k * (c : R) = a ^ (k + 1) * y}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro c₁ c₂ ⟨k₁, y₁, h₁⟩ ⟨k₂, y₂, h₂⟩
        refine ⟨k₁ + k₂, y₁ + y₂, ?_⟩
        have e₁ : a ^ (k₁ + k₂) * (c₁ : R) = a ^ (k₁ + k₂ + 1) * y₁ := by
          rw [show k₁ + k₂ = k₂ + k₁ by ring, pow_add, mul_assoc, h₁, ← mul_assoc, ← pow_add]
          ring_nf
        have e₂ : a ^ (k₁ + k₂) * (c₂ : R) = a ^ (k₁ + k₂ + 1) * y₂ := by
          rw [pow_add, mul_assoc, h₂, ← mul_assoc, ← pow_add]; ring_nf
        simp only [Subring.coe_add, mul_add, e₁, e₂]
      smul_mem' := by
        rintro c' c ⟨k, y, hk⟩
        refine ⟨k, c' * y, ?_⟩
        simp only [smul_eq_mul, Subring.coe_mul]
        rw [← mul_assoc, ← center_comm c' (a ^ k), mul_assoc, hk, ← mul_assoc,
          center_comm c' (a ^ (k + 1)), mul_assoc] }
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨k, y, hk⟩ := h m hm a
    obtain ⟨e, he, -, hek⟩ := mem_locIdeal.mp hk
    have h1e : 1 - e ∈ J := by
      refine ⟨k, (1 - e : Subring.center R) * y, ?_⟩
      have hz : ((1 - e : Subring.center R) : R) * (a ^ k - a ^ (k + 1) * y) = 0 := by
        push_cast; rw [sub_mul, one_mul, hek, sub_self]
      calc a ^ k * ((1 - e : Subring.center R) : R)
          = ((1 - e : Subring.center R) : R) * a ^ k := (center_comm _ _).symm
        _ = ((1 - e : Subring.center R) : R) * (a ^ (k + 1) * y) := by
          rw [mul_sub] at hz; exact sub_eq_zero.mp hz
        _ = a ^ (k + 1) * (((1 - e : Subring.center R) : R) * y) := by
          rw [← mul_assoc, center_comm, mul_assoc]
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.add_mem he (hle h1e)))
  obtain ⟨k, y, hk⟩ : (1 : Subring.center R) ∈ J := hJ ▸ Submodule.mem_top
  refine ⟨k + 1, y, k.succ_pos, ?_⟩
  simp only [OneMemClass.coe_one, mul_one] at hk
  rw [pow_succ', hk, ← mul_assoc, ← pow_succ']

/-! ### The Artinian case -/

/-- An Artinian ring is a left max ring and strongly π-regular. -/
theorem P148_left_and_P45_of_isArtinianRing {A : Type u} [Ring A] [IsArtinianRing A] :
    P148.left A ∧ P45 A :=
  have h82 : P82.left A := (T94 (R := A) (show IsSemiprimaryRing A from inferInstance)).1
  ⟨T390_perfect_imp_max h82, T104 (Or.inl h82)⟩

/-- **Central coordinates make `R ⧸ 𝔪R` Artinian.**  If `c ∉ 𝔪` is central and
`c s = ∑ᵢ φᵢ(s) vᵢ` with central `φᵢ(s)`, then `R ⧸ 𝔪R` is spanned by the images of the `vᵢ`
over the field `C ⧸ 𝔪`. -/
theorem isArtinianRing_quotient_of_coords
    (hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c)
    {m : Ideal (Subring.center R)} [hm : m.IsMaximal] {t : ℕ} (c : Subring.center R)
    (hcm : c ∉ m) (v : Fin t → R) (φ : R → Fin t → R) (hφ : ∀ s i, φ s i ∈ Subring.center R)
    (hcoord : ∀ s, (c : R) * s = ∑ i, φ s i * v i) :
    IsArtinianRing (R ⧸ (locIdeal m).asIdeal) := by
  classical
  set A := R ⧸ (locIdeal m).asIdeal
  let _ : Field (Subring.center R ⧸ m) := Ideal.Quotient.field m
  let π : R →+* A := Ideal.Quotient.mk _
  let ψ : Subring.center R →+* A := π.comp (Subring.center R).subtype
  have hker : ∀ x ∈ m, ψ x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((TwoSidedIdeal.mem_asIdeal).mpr (coe_mem_locIdeal hreg hx))
  let ψ' : Subring.center R ⧸ m →+* A := Ideal.Quotient.lift m ψ hker
  have hψ' : ∀ x, ψ' (Ideal.Quotient.mk m x) = π x := fun _ => rfl
  have hcomm : ∀ (x : Subring.center R ⧸ m) (a : A), ψ' x * a = a * ψ' x := by
    intro x a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hψ', ← map_mul, ← map_mul, center_comm]
  let _ : Algebra (Subring.center R ⧸ m) A := ψ'.toAlgebra' hcomm
  have halg : ∀ x, algebraMap (Subring.center R ⧸ m) A (Ideal.Quotient.mk m x) = π x :=
    fun _ => rfl
  have hfin : Module.Finite (Subring.center R ⧸ m) A := by
    refine ⟨⟨Finset.univ.image fun i => π (v i), eq_top_iff.mpr fun s _ => ?_⟩⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    set u : Subring.center R ⧸ m := Ideal.Quotient.mk m c
    have hu : u ≠ 0 := fun h => hcm (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have key : u • π s = ∑ i, (Ideal.Quotient.mk m ⟨φ s i, hφ s i⟩) • π (v i) := by
      simp only [Algebra.smul_def, halg]
      change π c * π s = _
      rw [← map_mul, hcoord, map_sum]
      simp only [map_mul]
    have : π s = u⁻¹ • (u • π s) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [this, key]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (by simp)
  exact IsArtinianRing.of_finite (Subring.center R ⧸ m) A

end MarkovMaxPICore

end DartLean
