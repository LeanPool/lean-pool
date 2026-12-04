/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFMaxQuotientAbelian

/-! # Faith–Page Lemma 3.11G: right denominators in `Qˡ_max` of an FPF ring

Left-handed form of Faith–Page, *FPF Ring Theory*, LMS LN 88 (1984), **Lemma 3.11G**: for a left
nonsingular left FPF ring `B` with maximal left quotient ring `Q`, every `x ∈ Q` has finitely
many right denominators `rᵢ ∈ B` (`x rᵢ ∈ B`) with zero left annihilator in `B` — i.e.
`FlatEpi.HasRightDenoms x`, equivalently `B + Bx` embeds in a f.g. free left `B`-module, i.e.
`B → Q` is a flat epimorphism (Goodearl, *Ring Theory: Nonsingular Rings and Modules*, Thm 5.17;
Faith–Page 3.12).

## Proof

`1 = ∑ gⱼ` with `gⱼ` orthogonal **abelian** idempotents of `Q` (`Q` is regular, left
self-injective and left FPF, hence of type I with a full abelian idempotent:
`FPFQuot.exists_orthogonal_abelian_sum_maxLeftQuotientRing`).  For each abelian `g` and
`y ∈ Q g` (`exists_denoms_of_abelian`):

* cut `B` by the central idempotent `c` of Faith–Page 3.3B for `T = ann_B(Bg + By)`; then
  `c g = 0` (`T + B(1 - c)` is essential, `Q` is nonsingular over `B`);
* FPF applied to the faithful module `(Bg + By) ⊕ B ⧸ B(1 - c)` gives `B`-maps `φᵢ` with
  `1 - c = (1 - c) ∑ φᵢ(mᵢ)`; by density each `φᵢ` is right multiplication by `rᵢ = φᵢ(g) ∈ B`;
* if `w ∈ Q g` has `w rᵢ = 0` for all `i`, then `w = ∑ (1 - c) (w mᵢ) rᵢ`, and **abelianness**
  of `g` gives `w mᵢ = w (g mᵢ g) ∈ Q w` (`exists_mul_eq_of_isAbelianIdem`), so `w = 0`.

Taking `x gⱼ` for `y` and the denominators `gⱼ rᵢ ∈ B` proves the lemma.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- In a regular ring, for an abelian idempotent `g` and `w ∈ R g`, right multiplication by any
element of `g R g` keeps `w` inside the left ideal `R w`. -/
theorem exists_mul_eq_of_isAbelianIdem (hreg : IsVonNeumannRegular R) {g w : R}
    (hg : IsIdempotentElem g) (hab : IsAbelianIdem g) (hwg : w * g = w) (s : R) :
    ∃ z : R, w * (g * s * g) = z * w := by
  obtain ⟨v, hv⟩ := hreg w
  set h : R := g * v * w with hhdef
  have hh : IsIdempotentElem h := by
    change h * h = h
    rw [hhdef, show g * v * w * (g * v * w) = g * v * (w * g) * v * w by noncomm_ring, hwg,
      show g * v * w * v * w = g * v * (w * v * w) by noncomm_ring, ← hv]
  have hgh : g * h = h := by rw [hhdef, ← mul_assoc, ← mul_assoc, hg.eq]
  have hhg : h * g = h := by rw [hhdef, mul_assoc, hwg]
  have hwh : w * h = w := by
    rw [hhdef, ← mul_assoc, ← mul_assoc, hwg, ← hv]
  have key := hab h hh hgh hhg s
  refine ⟨w * (g * s * g) * g * v, ?_⟩
  calc w * (g * s * g) = w * h * (g * s * g) := by rw [hwh]
    _ = w * (g * s * g * h) := by rw [mul_assoc, key]
    _ = w * (g * s * g) * g * v * w := by rw [hhdef]; noncomm_ring

namespace FPFQuot

open MaxLeftQuotientRing FlatEpi

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- **Faith–Page 3.11G, the abelian piece.**  For an abelian idempotent `g` of `Q` and `y ∈ Q g`
there are finitely many `rᵢ ∈ B` with `g rᵢ, y rᵢ ∈ B` such that right multiplication by the
`rᵢ` is injective on `Q g`. -/
theorem exists_denoms_of_abelian (hns : IsLeftNonsingular B) (hfpf : P79.{u}.left B) {g y : Q}
    (hg : IsIdempotentElem g) (hab : IsAbelianIdem g) (hyg : y * g = y) :
    ∃ (k : ℕ) (r : Fin k → B), (∀ i, ∃ c : B, g * ofRing (r i) = ofRing c) ∧
      (∀ i, ∃ c : B, y * ofRing (r i) = ofRing c) ∧
      ∀ w : Q, w * g = w → (∀ i, w * ofRing (r i) = 0) → w = 0 := by
  classical
  have hregQ := isVonNeumannRegular hns
  have hsemi : P11 B := P11_of_P79_left_of_P73_left hfpf hns
  set M : Submodule B Q := Submodule.span B ({g, y} : Set Q) with hMdef
  have hgM : g ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have hyM : y ∈ M := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hMg : ∀ m ∈ M, m * g = m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact hg.eq
      · rw [Set.mem_singleton_iff.mp hx, hyg]
    | zero => rw [zero_mul]
    | add x z _ _ hx hz => rw [add_mul, hx, hz]
    | smul b x _ hx => rw [smul_def, mul_assoc, hx]
  -- `T = ann_B(M)`
  let T : Submodule B B :=
    { carrier := {b | ∀ m ∈ M, ofRing b * m = 0}
      zero_mem' := fun m _ => by rw [map_zero, zero_mul]
      add_mem' := fun {a b} ha hb m hm => by rw [map_add, add_mul, ha m hm, hb m hm, add_zero]
      smul_mem' := fun r b hb m hm => by
        rw [smul_eq_mul, map_mul, mul_assoc, hb m hm, mul_zero] }
  have hTmem : ∀ t, t ∈ T ↔ ∀ m ∈ M, ofRing t * m = 0 := fun t => Iff.rfl
  have hT2 : ∀ t ∈ T, ∀ r, t * r ∈ T := by
    intro t ht r m hm
    rw [map_mul, mul_assoc]
    have : ofRing r * m ∈ M := by rw [← smul_def]; exact M.smul_mem r hm
    exact ht _ this
  obtain ⟨c, hc, hcc, hTc, hcT⟩ := exists_central_of_twoSided hsemi hfpf T hT2
  have hcQ : ∀ q : Q, ofRing c * q = q * ofRing c := ofRing_mul_comm hcc
  have h1cc : ∀ x : B, x * (1 - c) = (1 - c) * x := fun x => by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcc x]
  have h1cQ : ∀ q : Q, ofRing (1 - c) * q = q * ofRing (1 - c) := ofRing_mul_comm h1cc
  -- `T + B(1 - c)` is essential
  set L : Submodule B B := T ⊔ Submodule.span B {1 - c} with hLdef
  have hLess : IsEssential L := by
    intro K hK0
    obtain ⟨z, hzK, hz0⟩ := (Submodule.ne_bot_iff K).mp hK0
    rw [Ne, Submodule.eq_bot_iff]
    push Not
    by_cases hzc : z * c = 0
    · refine ⟨z, ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨z, ?_⟩), hzK⟩, hz0⟩
      rw [smul_eq_mul, mul_sub, mul_one, hzc, sub_zero]
    · obtain ⟨t, htT, htz⟩ : ∃ t ∈ T, t * z ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hzc (hcT (z * c) (by rw [mul_assoc, hc]) fun t ht => hsemi _ fun r => ?_)
        rw [show z * c * t * r * (z * c * t) = z * c * (t * r * z) * c * t by noncomm_ring,
          hcon _ (hT2 t ht r), mul_zero, zero_mul, zero_mul]
      exact ⟨t * z, ⟨Submodule.mem_sup_left (hT2 t htT z), K.smul_mem t hzK⟩, htz⟩
  -- `c g = 0`
  have hcg : ofRing c * g = 0 := by
    refine eq_zero_of_forall_ofRing_mul_eq_zero (isDenseLeftIdeal_of_isEssential hns hLess)
      fun e he => ?_
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp he
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [map_add, add_mul, ← mul_assoc, ← map_mul, hTc t ht, ht g hgM, zero_add, ← mul_assoc,
      ← map_mul, smul_eq_mul, mul_assoc, sub_mul, one_mul, hc, sub_self, mul_zero, map_zero,
      zero_mul]
  -- FPF on the faithful module `M ⊕ B ⧸ B(1 - c)`
  set G : Submodule B B := Submodule.span B {1 - c} with hGdef
  have hfa : FaithfulSMul B (M × (B ⧸ G)) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.1 ?_⟩
    set b := r₁ - r₂
    have h0 : ∀ m : M × (B ⧸ G), b • m = 0 := fun m => by
      have := h m; rw [← sub_eq_zero] at this; exact (sub_smul r₁ r₂ m).trans this
    have hbT : b ∈ T := fun m hm => by
      have := congrArg (fun z : M × (B ⧸ G) => ((z.1 : M) : Q)) (h0 (⟨m, hm⟩, 0))
      simpa [smul_def] using this
    have hbc : b * c = 0 := by
      have := congrArg Prod.snd (h0 (0, Submodule.Quotient.mk c))
      rw [Prod.smul_snd, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero G).1 this)
      calc b * c = b * c * c := by rw [mul_assoc, hc]
        _ = a * (1 - c) * c := by rw [← ha, smul_eq_mul]
        _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hc, sub_self, mul_zero]
    rw [← hTc b hbT, hbc]
  have hfin : Module.Finite B (M × (B ⧸ G)) := by
    have : Module.Finite B M :=
      Module.Finite.iff_fg.2 (Submodule.fg_span (Set.toFinite _))
    infer_instance
  obtain ⟨k, Φ, hΦ⟩ := hfpf _ hfin hfa
  obtain ⟨v, hv⟩ := hΦ 1
  set φ : Fin k → (M →ₗ[B] B) := fun i => Φ ∘ₗ LinearMap.single B _ i ∘ₗ LinearMap.inl B M _
    with hφdef
  set ψ : Fin k → ((B ⧸ G) →ₗ[B] B) := fun i =>
    Φ ∘ₗ LinearMap.single B _ i ∘ₗ LinearMap.inr B M _ with hψdef
  have hsum : ∑ i, (φ i (v i).1 + ψ i (v i).2) = 1 := by
    rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hφdef, hψdef, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, ← Pi.single_add, Prod.mk_add_mk,
      add_zero, zero_add]
  have hψ : ∀ i z, (1 - c) * ψ i z = 0 := by
    intro i z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective G z
    have h2 : (1 - c) * ψ i (Submodule.Quotient.mk 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero G).2 (Submodule.mem_span_singleton_self _), map_zero]
    have h3 : ψ i (Submodule.Quotient.mk a) = a * ψ i (Submodule.Quotient.mk 1) := by
      rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h3, ← mul_assoc, ← h1cc a, mul_assoc, h2, mul_zero]
  have hone : 1 - c = ∑ i, (1 - c) * φ i (v i).1 := by
    calc 1 - c = (1 - c) * ∑ i, (φ i (v i).1 + ψ i (v i).2) := by rw [hsum, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_add, hψ, add_zero]
  -- each `φᵢ` is right multiplication by `rᵢ = φᵢ(g)`
  set r : Fin k → B := fun i => φ i ⟨g, hgM⟩ with hrdef
  have hφr : ∀ i (m : M), ofRing (φ i m) = (m : Q) * ofRing (r i) := by
    intro i m
    obtain ⟨D, hD, hDm⟩ := exists_dense_mul_mem (m : Q)
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_ofRing_mul_eq_zero hD fun d hd => ?_
    obtain ⟨b, hb⟩ := hDm d hd
    have hdm : d • m = b • (⟨g, hgM⟩ : M) := Subtype.ext (by
      rw [SetLike.val_smul, SetLike.val_smul, smul_def, smul_def, hb, ← hb, mul_assoc,
        hMg _ m.property])
    have h1 : d * φ i m = b * r i := by
      rw [← smul_eq_mul, ← map_smul, hdm, map_smul, smul_eq_mul]
    rw [mul_sub, ← map_mul, h1, map_mul, ← mul_assoc, hb, sub_self]
  refine ⟨k, r, fun i => ⟨r i, ?_⟩, fun i => ⟨φ i ⟨y, hyM⟩, (hφr i ⟨y, hyM⟩).symm⟩, ?_⟩
  · exact (hφr i ⟨g, hgM⟩).symm
  intro w hwg hwr
  have hwc : w * ofRing c = 0 := by
    rw [← hwg, mul_assoc, ← hcQ g, hcg, mul_zero]
  have hw1 : w = w * ofRing (1 - c) := by
    rw [map_sub, map_one, mul_sub, mul_one, hwc, sub_zero]
  rw [hw1, hone, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨z, hz⟩ := exists_mul_eq_of_isAbelianIdem hregQ hg hab hwg ((v i).1 : Q)
  have hwm : w * ((v i).1 : Q) = w * (g * ((v i).1 : Q) * g) := by
    rw [mul_assoc g, hMg _ (v i).1.property, ← mul_assoc, hwg]
  calc w * ofRing ((1 - c) * φ i (v i).1)
      = w * (ofRing (1 - c) * (((v i).1 : Q) * ofRing (r i))) := by rw [map_mul, hφr]
    _ = ofRing (1 - c) * (w * ((v i).1 : Q) * ofRing (r i)) := by
        rw [← mul_assoc, ← h1cQ w]; noncomm_ring
    _ = ofRing (1 - c) * (z * (w * ofRing (r i))) := by rw [hwm, hz]; noncomm_ring
    _ = 0 := by rw [hwr i, mul_zero, mul_zero]

/-- **Faith–Page Lemma 3.11G (left-handed), in denominator form.**  Over a left nonsingular left
FPF ring `B`, every element of `Q = Qˡ_max(B)` has right denominators. -/
theorem hasRightDenoms (hns : IsLeftNonsingular B) (hfpf : P79.{u}.left B) (x : Q) :
    HasRightDenoms x := by
  classical
  obtain ⟨n, g, hgi, hgab, -, -, hgsum⟩ :=
    exists_orthogonal_abelian_sum_maxLeftQuotientRing hns hfpf (f := (1 : Q))
      IsIdempotentElem.one
  have hA := fun j => exists_denoms_of_abelian hns hfpf (hgi j) (hgab j) (y := x * g j)
    (by rw [mul_assoc, (hgi j).eq])
  choose k r hr1 hr2 hinj using hA
  choose s hs using hr1
  refine ⟨∑ j, k j, fun t => s (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2,
    fun t => ?_, fun b hb => ?_⟩
  · set p := finSigmaFinEquiv.symm t
    obtain ⟨c, hc⟩ := hr2 p.1 p.2
    exact ⟨c, by rw [← hs, ← mul_assoc, hc]⟩
  · have hbg : ∀ j, ofRing b * g j = 0 := by
      intro j
      refine hinj j _ (by rw [mul_assoc, (hgi j).eq]) fun i => ?_
      have := hb (finSigmaFinEquiv ⟨j, i⟩)
      have hp : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨j, i⟩ : (j : Fin n) × Fin (k j))) =
          ⟨j, i⟩ := Equiv.symm_apply_apply _ _
      simp only at this
      rw [hp] at this
      rw [mul_assoc, hs, ← map_mul, this, map_zero]
    apply ofRing_injective
    rw [map_zero, ← mul_one (ofRing b), ← hgsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => hbg j

/-- **Faith–Page 3.12 (left-handed)**: for a left nonsingular left FPF ring, `B → Qˡ_max(B)` is a
flat epimorphism. -/
theorem isFlatEpi (hns : IsLeftNonsingular B) (hfpf : P79.{u}.left B) : IsFlatEpi B :=
  hasRightDenoms hns hfpf

/-- **Faith–Page 3.31.1 (iv ⟹ ii), T100248.**  A right nonsingular, right FPF, right semihereditary
ring is left semihereditary: `P71_right_of_isFlatEpi` on `Rᵐᵒᵖ`, with the flat-epimorphism
input from Faith–Page 3.11G/3.12 (`isFlatEpi`). -/
theorem P71_left_of_P71_right_of_P79_right_of_P73_right' {R : Type u} [Ring R]
    (hfpf : P79.{u}.right R) (hns : P73.right R) (h71 : P71.right R) : P71.left R := by
  have h : P71.right Rᵐᵒᵖ := P71_right_of_isFlatEpi (B := Rᵐᵒᵖ) hns h71 (isFlatEpi hns hfpf)
  exact P71.well_defined (RingEquiv.opOp R).symm h

/-- **A regular ring is its own maximal left quotient ring as soon as `R → Qˡ_max(R)` is a flat
epimorphism**: right denominators `rᵢ` with `l(rᵢ) = 0` generate `R` as a right ideal (regular),
so `1 = ∑ rᵢ aᵢ` and `x = ∑ (x rᵢ) aᵢ ∈ R`. -/
theorem ofRing_surjective_of_isFlatEpi {R : Type u} [Ring R] (hreg : IsVonNeumannRegular R)
    (hFE : IsFlatEpi R) : Function.Surjective (ofRing : R →+* MaxLeftQuotientRing R) := by
  classical
  intro x
  obtain ⟨k, r, hr, hinj⟩ := hFE x
  have hregop : IsVonNeumannRegular Rᵐᵒᵖ := P14.symmetric (R := R) hreg
  set I : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun i => MulOpposite.op (r i)) with hIdef
  obtain ⟨e, he, hI⟩ := exists_isIdempotentElem_span_eq_of_fg hregop I
    (Submodule.fg_span (Set.finite_range _))
  have hre : ∀ i, MulOpposite.op (r i) * e = MulOpposite.op (r i) := fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hI ▸ Submodule.subset_span ⟨i, rfl⟩)
  have he1 : e = 1 := by
    have h0 : 1 - e.unop = 0 := hinj _ fun i => by
      have := congrArg MulOpposite.unop (hre i)
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
      rw [sub_mul, one_mul, this, sub_self]
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_one]
    exact (sub_eq_zero.mp h0).symm
  have h1 : (1 : Rᵐᵒᵖ) ∈ I := by
    rw [hI, he1]; exact Ideal.mem_span_singleton_self 1
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Rᵐᵒᵖ).1 h1
  have hsum : ∑ i, r i * (a i).unop = 1 := by
    have := congrArg MulOpposite.unop ha
    simpa [smul_eq_mul] using this
  choose c hc using hr
  refine ⟨∑ i, c i * (a i).unop, ?_⟩
  rw [map_sum]
  calc ∑ i, ofRing (c i * (a i).unop) = ∑ i, x * ofRing (r i) * ofRing (a i).unop :=
        Finset.sum_congr rfl fun i _ => by rw [map_mul, hc]
    _ = x * ofRing (∑ i, r i * (a i).unop) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
    _ = x := by rw [hsum, map_one, mul_one]

/-- **Faith–Page 3.13C (Page), T100219, left-handed.**  A von Neumann regular left FPF ring is left
self-injective: by 3.11G/3.12 (`isFlatEpi`) it equals its maximal left quotient ring
(`ofRing_surjective_of_isFlatEpi`), which is left self-injective (Johnson–Utumi).  This bypasses
Faith–Page's route through 3.13A/B (Sandomierski) and Utumi's continuity criterion. -/
theorem P80_left_of_P14_of_P79_left' {R : Type u} [Ring R] (hreg : P14 R)
    (hfpf : P79.{u}.left R) : P80.left R := by
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hbij : Function.Bijective (ofRing : R →+* MaxLeftQuotientRing R) :=
    ⟨ofRing_injective, ofRing_surjective_of_isFlatEpi hreg (isFlatEpi hns hfpf)⟩
  exact P80.well_defined (RingEquiv.ofBijective _ hbij).symm (injective hns)

/-- **Faith–Page 3.14B, T100271, left ⟹ right.**  A von Neumann regular left FPF ring is right FPF
(and right self-injective). -/
theorem P79_right_of_P14_of_P79_left' {R : Type u} [Ring R] (hreg : P14 R)
    (hfpf : P79.{u}.left R) : P80.right R ∧ P79.{u}.right R :=
  P80_right_and_P79_right_of_P79_left hreg (P80_left_of_P14_of_P79_left' hreg hfpf) hfpf

end FPFQuot

end DartLean
