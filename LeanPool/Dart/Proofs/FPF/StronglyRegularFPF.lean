/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFRegularSelfInjective
public import LeanPool.Dart.Proofs.RingProperties.P79.Meta
public import LeanPool.Dart.Proofs.RingProperties.P80.Meta
public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingTheorems.T169
public import LeanPool.Dart.Proofs.RingTheorems.T100204
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Framework.RingRelationMeta

/-! # Strongly regular self-injective rings are FPF; the two sides of a regular FPF ring

* `P79_left_of_P12_of_P80_left` — **Faith–Page 3.9B**: a strongly regular left
  self-injective ring is left FPF (a f.g. faithful `M = ∑ R mᵢ` receives `R ↪ Mⁿ`,
  `r ↦ (r mᵢ)`, because annihilators of elements are two-sided; self-injectivity splits it).
* `P12_corner_of_isAbelianIdem` — the corner of an abelian idempotent of a regular ring is
  strongly regular.
* `P79_left_of_full_abelianIdem` — a regular left self-injective ring with a full abelian
  idempotent is left FPF (3.9B for the corner + Morita invariance `MP1_P79`).  This is the
  `←` of Faith–Page 3.11E/3.11F in the form stage 2 needs.
* `P80_right_and_P79_right_of_full_abelianIdem` — the same ring is also **right**
  self-injective and **right** FPF: the corner is strongly regular, so left ⟹ right
  self-injective (Utumi 1963, Thm 1.4 = `P80_iff_of_P12` below), and both properties climb back
    to `R`
  along the full corner on the opposite side.
* `P80_right_and_P79_right_of_P79_left` — **Faith–Page 3.14B, given self-injectivity**: a
  regular, left self-injective, left FPF ring is right self-injective and right FPF
  (`FPFRegular.exists_full_abelianIdem` + the previous item).
-/

@[expose] public section

universe u

namespace DartLean



section UtumiStronglyRegular

variable {R : Type u} [Ring R]

open MulOpposite

/-- Left-handed core: a strongly regular, right self-injective ring is left self-injective. -/
theorem P80_left_of_P12_of_P80_right (h12 : P12 R) (hinj : P80.right R) : P80.left R := by
  obtain ⟨hreg, hred⟩ := h12
  have hc : ∀ e : R, IsIdempotentElem e → ∀ r, e * r = r * e := P40_of_P10 hred
  choose y hy using hreg
  -- `eₓ = y x`
  have hidem : ∀ x : R, IsIdempotentElem (y x * x) := fun x => by
    change y x * x * (y x * x) = y x * x
    rw [mul_assoc, ← mul_assoc x, ← hy x]
  have hxe : ∀ x : R, x * (y x * x) = x := fun x => by rw [← mul_assoc, ← hy x]
  have hex : ∀ x : R, y x * x * x = x := fun x => by rw [hc _ (hidem x) x, hxe]
  have hcen : ∀ x : R, y x * x ∈ Subring.center R := fun x =>
    Subring.mem_center_iff.mpr fun g => (hc _ (hidem x) g).symm
  refine Module.Baer.injective fun I f => ?_
  have heI : ∀ x ∈ I, y x * x ∈ I := fun x hx => I.smul_mem _ hx
  have hrI : ∀ x ∈ I, ∀ r, x * r ∈ I := fun x hx r => by
    rw [← hxe x, mul_assoc, hc _ (hidem x) r, ← mul_assoc]
    exact I.smul_mem _ (heI x hx)
  -- `f (e • z) = e * f z`
  have hfsmul : ∀ (a z : R) (hz : z ∈ I), f ⟨a * z, I.smul_mem a hz⟩ = a * f ⟨z, hz⟩ :=
    fun a z hz => f.map_smul a ⟨z, hz⟩
  -- the key compatibility
  have key : ∀ x (hx : x ∈ I) e (he : e ∈ I), e ∈ Subring.center R → e * x = x →
      f ⟨e, he⟩ * x = f ⟨y x * x, heI x hx⟩ * x := by
    intro x hx e he hide hex'
    have hce : ∀ r, r * e = e * r := Subring.mem_center_iff.mp hide
    have h1 : y x * x * e = y x * x := by
      rw [hce, ← mul_assoc, ← hce (y x), mul_assoc, hex']
    have h2 : f ⟨y x * x, heI x hx⟩ = y x * x * f ⟨e, he⟩ := by
      rw [← hfsmul]; congr 2; exact h1.symm
    rw [h2, hc _ (hidem x), mul_assoc, hex]
  -- the right-linear map `g` on the right ideal `I`
  let I' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
    { carrier := {a | a.unop ∈ I}
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun c a ha => hrI _ ha c.unop }
  let g : I' →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun a => op (f ⟨y a.val.unop * a.val.unop, heI _ a.property⟩ * a.val.unop)
      map_add' := fun a b => by
        obtain ⟨⟨x⟩, hx⟩ := a
        obtain ⟨⟨z⟩, hz⟩ := b
        change x ∈ I at hx
        change z ∈ I at hz
        change op (f ⟨y (x + z) * (x + z), _⟩ * (x + z)) =
          op (f ⟨y x * x, _⟩ * x) + op (f ⟨y z * z, _⟩ * z)
        set ex := y x * x
        set ez := y z * z
        set E := ex + (1 - ex) * ez with hE
        have heI' : E ∈ I := I.add_mem (heI x hx) (I.smul_mem _ (heI z hz))
        have hid : E ∈ Subring.center R :=
          Subring.add_mem _ (hcen x) (Subring.mul_mem _ (Subring.sub_mem _ (Subring.one_mem _)
            (hcen x)) (hcen z))
        have hEx : E * x = x := by
          rw [hE, add_mul, hex, mul_assoc, hc _ (hidem z) x, ← mul_assoc, sub_mul, one_mul, hex,
            sub_self, zero_mul, add_zero]
        have hEz : E * z = z := by
          rw [hE, add_mul, mul_assoc (1 - ex), hex, sub_mul, one_mul]
          abel
        have hExz : E * (x + z) = x + z := by rw [mul_add, hEx, hEz]
        rw [← key _ (I.add_mem hx hz) _ heI' hid hExz, ← key _ hx _ heI' hid hEx,
          ← key _ hz _ heI' hid hEz, mul_add, op_add]
      map_smul' := fun c a => by
        obtain ⟨⟨x⟩, hx⟩ := a
        obtain ⟨r⟩ := c
        change x ∈ I at hx
        change op (f ⟨y (x * r) * (x * r), _⟩ * (x * r)) = op r * op (f ⟨y x * x, _⟩ * x)
        have he : y x * x * (x * r) = x * r := by rw [← mul_assoc, hex]
        rw [← key _ (hrI x hx r) _ (heI x hx) (hcen x) he, ← op_mul, mul_assoc] }
  obtain ⟨G, hG⟩ := Module.Baer.of_injective hinj I' g
  set d := (G 1).unop
  have hd : ∀ x (hx : x ∈ I), d * x = f ⟨y x * x, heI x hx⟩ * x := fun x hx => by
    have h1 := hG (op x) hx
    have h2 : G (op x) = op x * G 1 := by rw [← smul_eq_mul, ← G.map_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    exact congrArg unop h1
  refine ⟨LinearMap.toSpanSingleton R R d, fun x hx => ?_⟩
  change x * d = f ⟨x, hx⟩
  have hfe : f ⟨y x * x, heI x hx⟩ = d * (y x * x) := by
    rw [hd _ (heI x hx), ← key _ (heI x hx) _ (heI x hx) (hcen x) (hidem x).eq,
      ← hc _ (hidem x), ← hfsmul]
    congr 2; exact (hidem x).eq.symm
  have hfx : f ⟨x, hx⟩ = x * f ⟨y x * x, heI x hx⟩ := by
    rw [← hfsmul]; congr 2; exact (hxe x).symm
  rw [hfx, hfe, ← hc _ (hidem x), ← mul_assoc, hxe]

/-- Utumi (Proc. AMS 14 (1963), Thm 1.4; C. Faith, *Rings and Things* (1999), remark after Cor.
    5.50):
a strongly regular ring is left self-injective iff right self-injective. -/
theorem P80_iff_of_P12 : (P12 R ∧ P80.right R → P80.left R) ∧ (P12 R ∧ P80.left R →
    P80.right R) :=
  ⟨fun h => P80_left_of_P12_of_P80_right h.1 h.2,
    fun h => P80_left_of_P12_of_P80_right (P12.symmetric h.1)
      (RingProperty.right_op_of_left R h.2)⟩

end UtumiStronglyRegular

variable {R : Type u} [Ring R]

open MulOpposite

/-- **Faith–Page 3.9B (←).**  A strongly regular left self-injective ring is left FPF. -/
theorem P79_left_of_P12_of_P80_left (h12 : P12 R) (hinj : P80.left R) : P79.left R := by
  classical
  have hc : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e := (T169.mp h12).1
  obtain ⟨hreg, -⟩ := h12
  intro M _ _ hfin hfaith
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  -- right multiples of `r` are left multiples of `r`
  have hright : ∀ r t : R, ∃ t' : R, r * t = t' * r := by
    intro r t
    obtain ⟨w, hw⟩ := hreg r
    have hwr : IsIdempotentElem (w * r) := by
      change w * r * (w * r) = w * r
      rw [show w * r * (w * r) = w * (r * w * r) by noncomm_ring, ← hw]
    refine ⟨r * t * w, ?_⟩
    calc r * t = r * (w * r) * t := by rw [← mul_assoc, ← hw]
      _ = r * t * (w * r) := by rw [mul_assoc, hc _ hwr t, ← mul_assoc]
      _ = r * t * w * r := by noncomm_ring
  set φ : R →ₗ[R] (Fin n → M) := LinearMap.pi fun i => LinearMap.toSpanSingleton R M (s i)
    with hφdef
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    have hri : ∀ i, r • s i = 0 := fun i => by
      have := congrFun hr i
      simpa [hφdef] using this
    have hall : ∀ m : M, ∀ t : R, (r * t) • m = 0 := by
      intro m
      have hm : m ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro t
        obtain ⟨t', ht'⟩ := hright r t
        rw [ht', mul_smul, hri i, smul_zero]
      | zero => intro t; rw [smul_zero]
      | add x y _ _ hx hy => intro t; rw [smul_add, hx t, hy t, add_zero]
      | smul a x _ hx => intro t; rw [smul_smul, mul_assoc]; exact hx _
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
    rw [zero_smul, ← mul_one r]
    exact hall m 1
  obtain ⟨h, hh⟩ := hinj.out φ hφ LinearMap.id
  exact ⟨n, h, fun r => ⟨φ r, hh r⟩⟩

/-- The corner `G R G` of an abelian idempotent of a regular ring is strongly regular. -/
theorem P12_corner_of_isAbelianIdem (hreg : IsVonNeumannRegular R) {G : R}
    (hG : IsIdempotentElem G) (hab : IsAbelianIdem G) : P12 hG.Corner := by
  refine T169.mpr ⟨fun f hf x => ?_, Corner.isVonNeumannRegular hG hreg⟩
  have hf' : IsIdempotentElem f.val := by
    have := congrArg Subtype.val hf.eq
    exact this
  have h := hab f.val hf' (Corner.mul_val hG f) (Corner.val_mul hG f) x.val
  have hx : G * x.val * G = x.val := by rw [mul_assoc, Corner.val_mul hG x, Corner.mul_val hG x]
  rw [hx] at h
  exact Subtype.ext h

/-- `1 = ∑ aᵢ G bᵢ` makes `G` full in the sense of `TwoSidedIdeal.span`. -/
theorem span_eq_top_of_sum {G : R} {n : ℕ} {a b : Fin n → R}
    (hsum : ∑ i, a i * G * b i = 1) : TwoSidedIdeal.span ({G} : Set R) = ⊤ := by
  refine TwoSidedIdeal.one_mem_iff _ |>.mp ?_
  rw [← hsum]
  refine sum_mem fun i _ => ?_
  exact TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))

/-- **Faith–Page 3.11E/3.11F (←), structural form.**  A regular left self-injective ring with a
full abelian idempotent is left FPF. -/
theorem P79_left_of_full_abelianIdem (hreg : IsVonNeumannRegular R) (hinj : P80.left R)
    {G : R} (hG : IsIdempotentElem G) (hab : IsAbelianIdem G)
    (hfull : TwoSidedIdeal.span ({G} : Set R) = ⊤) : P79.left R := by
  have hC : P79.left hG.Corner :=
    P79_left_of_P12_of_P80_left (P12_corner_of_isAbelianIdem hreg hG hab)
      (MP8_P80 hG hfull hinj)
  exact MP1_P79 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG hfull)) hC

/-- The opposite of a corner is the corner of the opposite. -/
def opCornerEquiv' {e : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem (op e)) :
    (he.Corner)ᵐᵒᵖ ≃+* he'.Corner where
  toFun x := ⟨op (unop x).val, (Subsemigroup.mem_corner_iff he').mpr
    ⟨by rw [← op_mul, Corner.val_mul he], by rw [← op_mul, Corner.mul_val he]⟩⟩
  invFun y := op ⟨unop y.val, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by simpa using congrArg unop (Corner.val_mul he' y),
      by simpa using congrArg unop (Corner.mul_val he' y)⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := Subtype.ext (op_mul (unop y).val (unop x).val)
  map_add' x y := Subtype.ext (op_add (unop x).val (unop y).val)

/-- **A regular left self-injective ring with a full abelian idempotent is right self-injective
and right FPF.**  The corner `C = G R G` is strongly regular and left self-injective
(`MP8_P80`), hence right self-injective (Utumi 1963, Thm 1.4: `P80_iff_of_P12`); `Cᵐᵒᵖ` is then
strongly regular left self-injective, so left FPF (3.9B); both transfer to `Rᵐᵒᵖ` along its full
corner at `op G ≅ Cᵐᵒᵖ` (`MP1_P80`, `MP1_P79`). -/
theorem P80_right_and_P79_right_of_full_abelianIdem (hreg : IsVonNeumannRegular R)
    (hinj : P80.left R) {G : R} (hG : IsIdempotentElem G) (hab : IsAbelianIdem G)
    (hfull : TwoSidedIdeal.span ({G} : Set R) = ⊤) : P80.right R ∧ P79.right R := by
  have h12 : P12 hG.Corner := P12_corner_of_isAbelianIdem hreg hG hab
  have hCl : P80.left hG.Corner := MP8_P80 hG hfull hinj
  have hCr : P80.right hG.Corner := (P80_iff_of_P12 (R := hG.Corner)).2 ⟨h12, hCl⟩
  -- `Cᵐᵒᵖ` is strongly regular and left self-injective
  have h12op : P12 (hG.Corner)ᵐᵒᵖ := P12.symmetric h12
  have hCop : P80.left (hG.Corner)ᵐᵒᵖ := hCr
  have hFop : P79.left (hG.Corner)ᵐᵒᵖ := P79_left_of_P12_of_P80_left h12op hCop
  -- transport to the corner of `Rᵐᵒᵖ` at `op G`
  have hG' : IsIdempotentElem (op G) := by
    change op G * op G = op G
    rw [← op_mul, hG.eq]
  have hfull' := RingRelationMeta.span_op_eq_top hfull
  set ψ := opCornerEquiv' hG hG' with hψdef
  have hM : IsMoritaEquivalent ℤ hG'.Corner Rᵐᵒᵖ :=
    IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG' hfull')
  refine ⟨?_, ?_⟩
  · have : P80.left hG'.Corner := P80.well_defined ψ hCop
    exact MP1_P80 hM this
  · have : P79.left hG'.Corner := P79.well_defined ψ hFop
    exact MP1_P79 hM this

/-- **Faith–Page 3.14B, modulo self-injectivity.**  A regular, left self-injective, left FPF ring
is right self-injective and right FPF.  (Stage 2 of T100271 only has to supply left
self-injectivity, i.e. `T100219`.) -/
theorem P80_right_and_P79_right_of_P79_left (hreg : P14 R) (hinj : P80.left R)
    (hfpf : P79.left R) : P80.right R ∧ P79.right R := by
  obtain ⟨G, hG, hab, n, a, b, hsum⟩ := FPFRegular.exists_full_abelianIdem hfpf hreg hinj
  exact P80_right_and_P79_right_of_full_abelianIdem hreg hinj hG hab (span_eq_top_of_sum hsum)

end DartLean
