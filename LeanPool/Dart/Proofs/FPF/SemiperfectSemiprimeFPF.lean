/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.FaithPage
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingProperties.P71.Meta
public import LeanPool.Dart.Proofs.RingProperties.P25.Meta
public import LeanPool.Dart.Proofs.ChainConditions.PFSemilocal
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-! # Semiperfect semiprime left FPF rings are left semihereditary (Faith–Page 3.25)

C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture Note Series 88 (1984), Prop. 3.25 (via 3.4
and 2.1A–2.1C), proved elementwise for **left** FPF rings:

* `exists_central_idem` — semiprime + left FPF: `r(T) = Ru`, `u` a central idempotent, for any
  two-sided ideal `T` (`R/T × R/r(T)` is faithful, so `r(T) + r(r(T)) = R`).
* `IsBlock e f` / `exists_isBlock` — the central idempotent of the block of a local idempotent
  `e` (`f ∈ ReR`); `eq_zero_or_eq_zero` (the block is prime); `IsBlock.eq_or_mul_eq_zero`.
* `mul_eq_zero_of_split` (`R e` splits off `R ⧸ L`, `1 - e ∈ L` ⟹ `L e = 0`), `split_cyclic`
  (FPF peeling against `R⧸L₁ × R⧸L₂ × R(1-f)`), `uniform` (`R e` uniform),
  `corner_mul_eq_zero` / `corner_chain` (`eRe` is a left chain domain).
* `P71_left_of_chain_domain` (generic), `P71_left_corner`, `P71_left_block` (Morita to the
  full corner), `P71_left` (product of blocks): **semiperfect + semiprime + left FPF ⟹ left
  semihereditary**. -/

@[expose] public section

namespace DartLean



universe u

namespace SPFPF

open FaithPage

variable {R : Type u} [Ring R]

/-! ### Generic lemmas -/

/-- In a local corner, a central idempotent cuts `e` to `0` or `e`. -/
theorem mul_central_eq_zero_or_eq {e u : R} (he : IsLocalIdempotent e) (hu : IsIdempotentElem u)
    (hc : ∀ x, x * u = u * x) : e * u = 0 ∨ e * u = e := by
  have hei := he.isIdempotentElem
  have h1 : e * (e * u) = e * u := by rw [← mul_assoc, hei.eq]
  have h2 : e * u * e = e * u := by rw [mul_assoc, ← hc e, ← mul_assoc, hei.eq]
  have hid : IsIdempotentElem (e * u) := by
    change e * u * (e * u) = e * u
    rw [← mul_assoc, h2, mul_assoc, hu.eq]
  rcases he.mem_jacobson_or_isUnit (e * u) h1 h2 with hJ | ⟨b, -, -, hab, -⟩
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson hid hJ)
  · refine Or.inr ?_
    calc e * u = e * u * (e * u * b) := by rw [hab, h2]
      _ = e * u * b := by rw [← mul_assoc, hid.eq]
      _ = e := hab

/-- If `R e` splits off the cyclic module `R ⧸ L` with `1 - e ∈ L`, then `L e = 0`. -/
theorem mul_eq_zero_of_split {e : R} (he : IsLocalIdempotent e) {L : Ideal R}
    (hL : 1 - e ∈ L)
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] R ⧸ L) (ρ : R ⧸ L →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (h : ∀ x, ρ (θ x) = x) {y : R} (hy : y ∈ L) : y * e = 0 := by
  have hei := he.isIdempotentElem
  set π := L.mkQ with hπ
  set w : R := (ρ (π 1) : R) with hw
  have hρ : ∀ z : R, (ρ (π z) : R) = z * w := by
    intro z
    have : π z = z • π 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, map_smul]; rfl
  have hπe : ∀ z : R, π z = π (z * e) := by
    intro z
    rw [hπ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have : z - z * e = z * (1 - e) := by rw [mul_sub, mul_one]
    rw [this]; exact L.mul_mem_left z hL
  have hwe : w * e = w := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (ρ (π 1)).property
  obtain ⟨s, hs⟩ := Submodule.mkQ_surjective L (θ ⟨e, Ideal.mem_span_singleton_self e⟩)
  have hθ : θ ⟨e, Ideal.mem_span_singleton_self e⟩ = π (e * s * e) := by
    have h1 : (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) =
        e • (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) :=
      Subtype.ext (by simp [smul_eq_mul, hei.eq])
    rw [h1, map_smul, ← hs]
    change π (e * s) = _
    rw [hπe]
  have he_eq : e = e * s * e * (e * w) := by
    have := congrArg Subtype.val (h ⟨e, Ideal.mem_span_singleton_self e⟩)
    rw [hθ, hρ] at this
    rw [← mul_assoc, mul_assoc (e * s) e e, hei.eq]
    exact this.symm
  set c := e * w with hc
  have hc1 : e * c = c := by rw [hc, ← mul_assoc, hei.eq]
  have hc2 : c * e = c := by rw [hc, mul_assoc, hwe]
  rcases he.mem_jacobson_or_isUnit c hc1 hc2 with hJ | ⟨d, -, -, hcd, -⟩
  · exact absurd (he_eq ▸ Ideal.mul_mem_left _ _ hJ) he.not_mem_jacobson
  · have hyeL : y * e ∈ L := by
      have : y * e = y - y * (1 - e) := by rw [mul_sub, mul_one]; abel
      rw [this]; exact L.sub_mem hy (L.mul_mem_left y hL)
    have h0 : y * e * w = 0 := by
      rw [← hρ, show π (y * e) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hyeL, map_zero]
      rfl
    calc y * e = y * e * e := by rw [mul_assoc, hei.eq]
      _ = y * e * (c * d) := by rw [hcd]
      _ = y * e * e * w * d := by rw [hc]; noncomm_ring
      _ = 0 := by rw [mul_assoc y e e, hei.eq, h0, zero_mul]

/-- `R e` never splits off `R u` when `e u = 0` and `u` is central. -/
theorem not_split_central {e u : R} (he : IsLocalIdempotent e) (hu : IsIdempotentElem u)
    (hc : ∀ x, x * u = u * x) (heu : e * u = 0)
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({u} : Set R)))
    (ρ : ↥(Ideal.span ({u} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)))
    (h : ∀ x, ρ (θ x) = x) : False := by
  have hei := he.isIdempotentElem
  set y : R := (θ ⟨e, Ideal.mem_span_singleton_self e⟩ : R)
  have hyu : y * u = y := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (θ ⟨e,
    Ideal.mem_span_singleton_self e⟩).property
  have hval : e = y * (ρ ⟨u, Ideal.mem_span_singleton_self u⟩ : R) := by
    have h1 : θ ⟨e, Ideal.mem_span_singleton_self e⟩ = y • (⟨u, Ideal.mem_span_singleton_self u⟩ :
      ↥(Ideal.span ({u} : Set R))) :=
      Subtype.ext (by simp [smul_eq_mul, y, hyu])
    have := congrArg Subtype.val (h ⟨e, Ideal.mem_span_singleton_self e⟩)
    rw [h1, map_smul] at this
    exact this.symm
  apply he.ne_zero
  calc e = e * u := by
        conv_lhs => rw [hval, ← hyu]
        rw [mul_assoc, ← hc (ρ _ : R), ← mul_assoc, ← hval]
    _ = 0 := heu

/-! ### Annihilators of two-sided ideals in semiprime left FPF rings -/

/-- The right annihilator `{z | T z = 0}` of a two-sided ideal, as a left ideal. -/
def rAnn (T : TwoSidedIdeal R) : Ideal R where
  carrier := {z | ∀ t ∈ T, t * z = 0}
  zero_mem' := fun t _ => mul_zero t
  add_mem' := fun ha hb t ht => by rw [mul_add, ha t ht, hb t ht, add_zero]
  smul_mem' := fun r z hz t ht => by
    rw [smul_eq_mul, ← mul_assoc]; exact hz _ (T.mul_mem_right _ _ ht)

theorem mem_rAnn {T : TwoSidedIdeal R} {z : R} : z ∈ rAnn T ↔ ∀ t ∈ T, t * z = 0 := Iff.rfl

theorem mul_mem_rAnn {T : TwoSidedIdeal R} {z : R} (hz : z ∈ rAnn T) (r : R) :
    z * r ∈ rAnn T := fun t ht => by rw [← mul_assoc, hz t ht, zero_mul]

/-- The right annihilator of a left ideal `B`, as a left ideal, when `B` is also a right ideal. -/
def rAnnI (B : Ideal R) (hB : ∀ z ∈ B, ∀ r, z * r ∈ B) : Ideal R where
  carrier := {w | ∀ z ∈ B, z * w = 0}
  zero_mem' := fun z _ => mul_zero z
  add_mem' := fun ha hb z hz => by rw [mul_add, ha z hz, hb z hz, add_zero]
  smul_mem' := fun r w hw z hz => by
    rw [smul_eq_mul, ← mul_assoc]; exact hw _ (hB z hz r)

/-- **Faith–Page 3.4 engine.**  In a semiprime left FPF ring, the right annihilator of a
two-sided ideal `T` is generated by a central idempotent `u`: `T u = 0` and every `z` with
`T z = 0` satisfies `z u = z`.  (`R ⧸ T × R ⧸ r(T)` is faithful, hence a generator, so
`r(T) + r(r(T)) = R`.) -/
theorem exists_central_idem (h11 : P11 R) (hFPF : P79.{u}.left R) (T : TwoSidedIdeal R) :
    ∃ u : R, IsIdempotentElem u ∧ (∀ x, x * u = u * x) ∧ (∀ t ∈ T, t * u = 0) ∧
      (∀ z, (∀ t ∈ T, t * z = 0) → z * u = z) := by
  classical
  set B := rAnn T with hBdef
  have hBr : ∀ z ∈ B, ∀ r, z * r ∈ B := fun z hz r => mul_mem_rAnn hz r
  set B' := rAnnI B hBr with hB'def
  have hB'r : ∀ w ∈ B', ∀ r, w * r ∈ B' := fun w hw r z hz => by
    rw [← mul_assoc, hw z hz, zero_mul]
  -- `T ∩ B = 0` and `B ∩ B' = 0` by semiprimeness
  have hTB : ∀ x, x ∈ T → x ∈ B → x = 0 := fun x hxT hxB =>
    h11 x fun r => by rw [mul_assoc]; exact (B.mul_mem_left r hxB) x hxT
  have hBB' : ∀ x, x ∈ B → x ∈ B' → x = 0 := fun x hxB hxB' =>
    h11 x fun r => by rw [mul_assoc]; exact (B'.mul_mem_left r hxB') x hxB
  set M := (R ⧸ T.asIdeal) × (R ⧸ B)
  have hfaith : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h1 : (Submodule.Quotient.mk r₁ : R ⧸ T.asIdeal) = Submodule.Quotient.mk r₂ := by
      have := congrArg Prod.fst (h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
      change r₁ • (Submodule.Quotient.mk 1 : R ⧸ T.asIdeal) = r₂ • Submodule.Quotient.mk 1 at this
      rwa [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at this
    have h2 : (Submodule.Quotient.mk r₁ : R ⧸ B) = Submodule.Quotient.mk r₂ := by
      have := congrArg Prod.snd (h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
      change r₁ • (Submodule.Quotient.mk 1 : R ⧸ B) = r₂ • Submodule.Quotient.mk 1 at this
      rwa [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at this
    rw [Submodule.Quotient.eq] at h1 h2
    rw [← sub_eq_zero]
    exact hTB _ (TwoSidedIdeal.mem_asIdeal.mp h1) h2
  obtain ⟨n, g, v, hsum⟩ := exists_trace_eq_one (hFPF M inferInstance hfaith)
  set e₁ : M := (Submodule.Quotient.mk 1, 0)
  set e₂ : M := (0, Submodule.Quotient.mk 1)
  have hp : ∀ i, g i e₁ ∈ B := fun i t ht => by
    have h0 : t • e₁ = 0 := by
      refine Prod.ext ?_ (smul_zero t)
      change t • (Submodule.Quotient.mk 1 : R ⧸ T.asIdeal) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact TwoSidedIdeal.mem_asIdeal.mpr ht
    rw [← smul_eq_mul, ← map_smul, h0, map_zero]
  have hq : ∀ i, g i e₂ ∈ B' := fun i z hz => by
    have h0 : z • e₂ = 0 := by
      refine Prod.ext (smul_zero z) ?_
      change z • (Submodule.Quotient.mk 1 : R ⧸ B) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hz
    rw [← smul_eq_mul, ← map_smul, h0, map_zero]
  choose a ha using fun i => Submodule.mkQ_surjective _ (v i).1
  choose b hb using fun i => Submodule.mkQ_surjective _ (v i).2
  have hv : ∀ i, v i = a i • e₁ + b i • e₂ := by
    intro i
    refine Prod.ext ?_ ?_
    · change (v i).1 = a i • (Submodule.Quotient.mk 1 : R ⧸ T.asIdeal) + b i • 0
      rw [smul_zero, add_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← ha i]; rfl
    · change (v i).2 = a i • 0 + b i • (Submodule.Quotient.mk 1 : R ⧸ B)
      rw [smul_zero, zero_add, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← hb i]; rfl
  set p : R := ∑ i, a i * g i e₁ with hpdef
  set q : R := ∑ i, b i * g i e₂ with hqdef
  have hpB : p ∈ B := Ideal.sum_mem _ fun i _ => B.mul_mem_left _ (hp i)
  have hqB' : q ∈ B' := Ideal.sum_mem _ fun i _ => B'.mul_mem_left _ (hq i)
  have hpq : p + q = 1 := by
    rw [← hsum, hpdef, hqdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hBq : ∀ z ∈ B, z * q = 0 := fun z hz => hqB' z hz
  have hidem : IsIdempotentElem p := by
    change p * p = p
    conv_rhs => rw [← mul_one p, ← hpq, mul_add, hBq p hpB, add_zero]
  refine ⟨p, hidem, fun x => ?_, fun t ht => hpB t ht, fun z hz => ?_⟩
  · have hx1 : x = x * p + x * q := by rw [← mul_add, hpq, mul_one]
    have hx2 : x = p * x + q * x := by rw [← add_mul, hpq, one_mul]
    have hmemB : x * p - p * x ∈ B := B.sub_mem (B.mul_mem_left x hpB) (hBr p hpB x)
    have heq : x * p - p * x = q * x - x * q := by
      have : x * p + x * q = p * x + q * x := hx1.symm.trans hx2
      rw [sub_eq_sub_iff_add_eq_add, this]; abel
    have hmemB' : x * p - p * x ∈ B' := heq ▸ B'.sub_mem (hB'r q hqB' x) (B'.mul_mem_left x hqB')
    exact sub_eq_zero.mp (hBB' _ hmemB hmemB')
  · have hzB : z ∈ B := hz
    calc z * p = z * p + z * q := by rw [hBq z hzB, add_zero]
      _ = z := by rw [← mul_add, hpq, mul_one]

/-! ### Two-sided ideals generated by one element -/

/-- A linear map out of `R b` (`b` idempotent) is right multiplication by the image of `b`. -/
theorem apply_eq_mul {a b : R} (hb : IsIdempotentElem b)
    (ρ : ↥(Ideal.span ({b} : Set R)) →ₗ[R] ↥(Ideal.span ({a} : Set R)))
    (x : ↥(Ideal.span ({b} : Set R))) : (ρ x : R) = (x : R) * (ρ ⟨b, Ideal.mem_span_singleton_self
      b⟩ : R) := by
  have hx : x = (x : R) • (⟨b, Ideal.mem_span_singleton_self b⟩ : ↥(Ideal.span ({b} : Set R))) :=
    Subtype.ext (by simpa [smul_eq_mul] using ((TauCeti.mem_span_singleton_iff_mul_eq_self hb).mp
      x.property).symm)
  conv_lhs => rw [hx, map_smul]
  rfl

/-- If `∀ r, x r e = 0` then `x` kills the two-sided ideal `ReR`. -/
theorem mul_eq_zero_of_mem_span {x e : R} (h : ∀ r, x * r * e = 0) :
    ∀ t ∈ TwoSidedIdeal.span ({e} : Set R), x * t = 0 := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {t | ∀ r, x * r * t = 0}
    (fun r => mul_zero _) (fun ha hb r => by rw [mul_add, ha r, hb r, add_zero])
    (fun ha r => by rw [mul_neg, ha r, neg_zero])
    (fun {a t} ht r => by rw [← mul_assoc, mul_assoc x r a]; exact ht _)
    (fun {t a} ht r => by rw [← mul_assoc, ht r, zero_mul])
  have hle : TwoSidedIdeal.span ({e} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by simpa [I] using h)
  intro t ht
  have := hle ht
  simp only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at this
  simpa using this 1

/-- For a central `c`, the set `{t | t c = t}` is a two-sided ideal; so if `e c = e` then every
`t ∈ ReR` has `t c = t`. -/
theorem mul_central_eq_self {e c : R} (hc : ∀ x, x * c = c * x) (hec : e * c = e) :
    ∀ t ∈ TwoSidedIdeal.span ({e} : Set R), t * c = t := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {t | t * c = t}
    (zero_mul c) (fun ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, ha, hb])
    (fun ha => by simp only [Set.mem_ofPred_eq] at *; rw [neg_mul, ha])
    (fun {a t} ht => by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, ht])
    (fun {t a} ht => by
      simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, hc a, ← mul_assoc, ht])
  have hle : TwoSidedIdeal.span ({e} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by simpa [I] using hec)
  intro t ht
  have := hle ht
  simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using this

/-- For a central `c`, if `e c = 0` then `t c = 0` for every `t ∈ ReR`. -/
theorem mul_central_eq_zero {e c : R} (hc : ∀ x, x * c = c * x) (hec : e * c = 0) :
    ∀ t ∈ TwoSidedIdeal.span ({e} : Set R), t * c = 0 := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {t | t * c = 0}
    (zero_mul c) (fun ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, ha, hb,
      add_zero])
    (fun ha => by simp only [Set.mem_ofPred_eq] at *; rw [neg_mul, ha, neg_zero])
    (fun {a t} ht => by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, ht, mul_zero])
    (fun {t a} ht => by
      simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, hc a, ← mul_assoc, ht, zero_mul])
  have hle : TwoSidedIdeal.span ({e} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by simpa [I] using hec)
  intro t ht
  have := hle ht
  simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using this

/-- In a semiprime ring, left and right annihilators of a two-sided ideal agree. -/
theorem mul_eq_zero_of_mul_eq_zero (h11 : P11 R) {T : TwoSidedIdeal R} {x : R}
    (h : ∀ t ∈ T, x * t = 0) : ∀ t ∈ T, t * x = 0 := fun t ht =>
  h11 _ fun r => by
    have h0 : x * (r * t) = 0 := h _ (T.mul_mem_left r t ht)
    calc t * x * r * (t * x) = t * (x * (r * t)) * x := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- If `∀ r, x r b = 0` then the two-sided ideal `RxR` kills `b`. -/
theorem mul_eq_zero_of_mem_span' {x b : R} (h : ∀ r, x * r * b = 0) :
    ∀ t ∈ TwoSidedIdeal.span ({x} : Set R), t * b = 0 := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {t | ∀ r, t * r * b = 0}
    (fun r => by rw [zero_mul, zero_mul]) (fun ha hb r => by rw [add_mul, add_mul, ha r, hb r,
      add_zero])
    (fun ha r => by rw [neg_mul, neg_mul, ha r, neg_zero])
    (fun {a t} ht r => by rw [mul_assoc, mul_assoc, ← mul_assoc t, ht r, mul_zero])
    (fun {t a} ht r => by rw [mul_assoc t a r]; exact ht _)
  have hle : TwoSidedIdeal.span ({x} : Set R) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by simpa [I] using h)
  intro t ht
  have := hle ht
  simp only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at this
  simpa using this 1

/-- A linear map out of `R e` (`e` idempotent) is determined by the image of `e`. -/
theorem apply_eq_smul {e : R} (he : IsIdempotentElem e) {N : Type*} [AddCommGroup N] [Module R N]
    (θ : ↥(Ideal.span ({e} : Set R)) →ₗ[R] N) (x : ↥(Ideal.span ({e} : Set R))) :
    θ x = (x : R) • θ ⟨e, Ideal.mem_span_singleton_self e⟩ := by
  have hx : x = (x : R) • (⟨e, Ideal.mem_span_singleton_self e⟩ : ↥(Ideal.span ({e} : Set R))) :=
    Subtype.ext (by simpa [smul_eq_mul] using ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      x.property).symm)
  conv_lhs => rw [hx, map_smul]

theorem mem_span_mul {e y w : R} (hy : y * e = y) : y * w ∈ TwoSidedIdeal.span ({e} : Set R) := by
  rw [← hy, mul_assoc]
  exact TwoSidedIdeal.mul_mem_left _ _ _
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl))

/-! ### Blocks -/

/-- `f` is the **block idempotent** of the local idempotent `e`: a central idempotent with
`e f = e`, `f ∈ ReR`, killed by every right annihilator of `ReR`. -/
structure IsBlock (e f : R) : Prop where
  idem : IsIdempotentElem f
  central : ∀ x, x * f = f * x
  mul_eq : e * f = e
  mem : f ∈ TwoSidedIdeal.span ({e} : Set R)
  ann : ∀ z, (∀ t ∈ TwoSidedIdeal.span ({e} : Set R), t * z = 0) → z * f = 0

section Block

variable (h11 : P11 R) (hFPF : P79.{u}.left R)
include h11 hFPF

/-- Every local idempotent of a semiperfect semiprime left FPF ring has a block idempotent. -/
theorem exists_isBlock {n : ℕ} {c : Fin n → R} (hc : CompleteOrthogonalIdempotents c)
    (hloc : ∀ i, IsLocalIdempotent (c i)) {e : R} (he : IsLocalIdempotent e) :
    ∃ f, IsBlock e f := by
  classical
  have hei := he.isIdempotentElem
  set T := TwoSidedIdeal.span ({e} : Set R) with hT
  obtain ⟨u, hu, hcen, hTu, hann⟩ := exists_central_idem h11 hFPF T
  have heT : e ∈ T := TwoSidedIdeal.subset_span rfl
  have heu : e * u = 0 := hTu e heT
  have hfc : ∀ x, x * (1 - u) = (1 - u) * x := fun x => by rw [mul_sub, sub_mul, hcen x]; simp
  refine ⟨1 - u, hu.one_sub, hfc, by rw [mul_sub, heu, mul_one, sub_zero], ?_,
    fun z hz => by rw [mul_sub, mul_one, hann z hz, sub_self]⟩
  have hci : ∀ i, c i * (1 - u) ∈ T := by
    intro i
    rcases mul_central_eq_zero_or_eq (hloc i) hu hcen with h0 | h1
    swap
    · rw [mul_sub, mul_one, h1, sub_self]; exact T.zero_mem
    rw [mul_sub, mul_one, h0, sub_zero]
    -- `R e × R u` is faithful
    set M := ↥(Ideal.span ({e} : Set R)) × ↥(Ideal.span ({u} : Set R))
    have hfaith : FaithfulSMul R M := by
      refine ⟨fun {r₁ r₂} hr => ?_⟩
      rw [← sub_eq_zero]
      set r := r₁ - r₂
      have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
      have h1 : ∀ y, r * y * e = 0 := fun y => by
        have := congrArg (fun m : M => (m.1 : R))
          (hz (⟨y * e, Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self e)⟩, 0))
        rw [mul_assoc]; exact this
      have h2 : r * u = 0 := by
        have := congrArg (fun m : M => (m.2 : R)) (hz (0, ⟨u, Ideal.mem_span_singleton_self u⟩))
        exact this
      have hTr := mul_eq_zero_of_mul_eq_zero h11 (mul_eq_zero_of_mem_span h1)
      rw [← hann r hTr, h2]
    obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace (hloc i)
      (exists_trace_eq_one (hFPF M inferInstance hfaith))
    rcases exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
    · have hval : c i = (θ' ⟨c i, Ideal.mem_span_singleton_self _⟩ : R) * (ρ' ⟨e,
        Ideal.mem_span_singleton_self e⟩ : R) := by
        have := congrArg Subtype.val (h' ⟨c i, Ideal.mem_span_singleton_self _⟩)
        rw [apply_eq_mul hei] at this
        exact this.symm
      rw [hval]
      exact mem_span_mul ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (θ' _).property)
    · exact (not_split_central (hloc i) hu hcen h0 θ' ρ' h').elim
  have : 1 - u = ∑ i, c i * (1 - u) := by rw [← Finset.sum_mul, hc.complete, one_mul]
  rw [this]
  exact sum_mem fun i _ => hci i

end Block

section BlockPrime

variable (h11 : P11 R) (hFPF : P79.{u}.left R)

include h11 hFPF in
/-- **The block is prime**: if `x` lies in the block of `e`, `b ∈ eR`, and `x R b = 0`, then
`x = 0` or `b = 0`. -/
theorem eq_zero_or_eq_zero {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) {x b : R}
    (hx : x * f = x) (hbe : e * b = b) (h : ∀ r, x * r * b = 0) : x = 0 ∨ b = 0 := by
  obtain ⟨u, hu, hcen, hTu, hann⟩ := exists_central_idem h11 hFPF (TwoSidedIdeal.span {x})
  have hbu : b * u = b := hann b (mul_eq_zero_of_mem_span' h)
  rcases mul_central_eq_zero_or_eq he hu hcen with h0 | h1
  · right
    calc b = e * b * u := by rw [hbe, hbu]
      _ = e * u * b := by rw [mul_assoc, hcen b, ← mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  · left
    have hfu : f * u = f := mul_central_eq_self hcen h1 f hb.mem
    have hxu : x * u = 0 := hTu x (TwoSidedIdeal.subset_span rfl)
    calc x = x * (f * u) := by rw [hfu, hx]
      _ = x * u * f := by rw [hcen f, mul_assoc]
      _ = 0 := by rw [hxu, zero_mul]

include hFPF in
/-- **FPF splitting against cyclic quotients.**  If `R ⧸ L₁ × R ⧸ L₂ × R(1-f)` is faithful
(`1 - e ∈ Lᵢ`), then `L₁ e = 0` or `L₂ e = 0`. -/
theorem split_cyclic {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) {L₁ L₂ : Ideal R}
    (h1 : 1 - e ∈ L₁) (h2 : 1 - e ∈ L₂)
    (hfaith : ∀ x, (∀ r, x * r ∈ L₁) → (∀ r, x * r ∈ L₂) → x * f = x → x = 0) :
    (∀ y ∈ L₁, y * e = 0) ∨ (∀ y ∈ L₂, y * e = 0) := by
  have hu := hb.idem.one_sub
  have hcen : ∀ x, x * (1 - f) = (1 - f) * x := fun x => by
    rw [mul_sub, sub_mul, hb.central x]; simp
  have heu : e * (1 - f) = 0 := by rw [mul_sub, mul_one, hb.mul_eq, sub_self]
  set M := (R ⧸ L₁) × ((R ⧸ L₂) × ↥(Ideal.span ({1 - f} : Set R)))
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    refine hfaith r (fun s => ?_) (fun s => ?_) ?_
    · have := congrArg Prod.fst (hz (Submodule.Quotient.mk s, 0))
      change r • (Submodule.Quotient.mk s : R ⧸ L₁) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    · have := congrArg (fun m : M => m.2.1) (hz (0, Submodule.Quotient.mk s, 0))
      change r • (Submodule.Quotient.mk s : R ⧸ L₂) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    · have := congrArg (fun m : M => (m.2.2 : R)) (hz (0, 0, ⟨1 - f, Ideal.mem_span_singleton_self
        _⟩))
      change r * (1 - f) = 0 at this
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
  obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace he (exists_trace_eq_one (hFPF M inferInstance hF))
  rcases exists_split_prod he θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  · exact Or.inl fun y hy => mul_eq_zero_of_split he h1 θ' ρ' h' hy
  rcases exists_split_prod he θ' ρ' h' with ⟨θ'', ρ'', h''⟩ | ⟨θ'', ρ'', h''⟩
  · exact Or.inr fun y hy => mul_eq_zero_of_split he h2 θ'' ρ'' h'' hy
  · exact (not_split_central he hu hcen heu θ'' ρ'' h'').elim

include h11 hFPF in
/-- **`eRe` is a domain.** -/
theorem corner_mul_eq_zero {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) {a b : R}
    (hae : a * e = a) (heb : e * b = b) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  set L : Ideal R := Ideal.span {a, 1 - e}
  by_cases hF : ∀ x, (∀ r, x * r ∈ L) → (∀ r, x * r ∈ L) → x * f = x → x = 0
  · have h1 : 1 - e ∈ L := Ideal.subset_span (by simp)
    have ha : a ∈ L := Ideal.subset_span (by simp)
    left
    rw [← hae]
    rcases split_cyclic hFPF he hb h1 h1 hF with h | h <;> exact h a ha
  · push Not at hF
    obtain ⟨x, hxL, -, hxf, hx0⟩ := hF
    refine Or.inr ((eq_zero_or_eq_zero h11 hFPF he hb hxf heb fun r => ?_).resolve_left hx0)
    obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (hxL r)
    rw [← hpq, add_mul, mul_assoc, hab, mul_zero, mul_assoc, sub_mul, one_mul, heb, sub_self,
      mul_zero, add_zero]

include h11 hFPF in
/-- **`R e` is uniform.** -/
theorem uniform {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) {I K : Ideal R}
    (hI : ∀ y ∈ I, y * e = y) (hK : ∀ y ∈ K, y * e = y) (hIK : ∀ y, y ∈ I → y ∈ K → y = 0) :
    (∀ y ∈ I, y = 0) ∨ (∀ y ∈ K, y = 0) := by
  have hei := he.isIdempotentElem
  set L₁ : Ideal R := I ⊔ Ideal.span {1 - e}
  set L₂ : Ideal R := K ⊔ Ideal.span {1 - e}
  have h1 : 1 - e ∈ L₁ := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have h2 : 1 - e ∈ L₂ := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hproj : ∀ {N : Ideal R}, (∀ y ∈ N, y * e = y) → ∀ z ∈ N ⊔ Ideal.span {1 - e},
      z * e ∈ N := by
    intro N hN z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [add_mul, hN y hy, mul_assoc, sub_mul, one_mul, hei.eq, sub_self, mul_zero, add_zero]
    exact hy
  have hF : ∀ x, (∀ r, x * r ∈ L₁) → (∀ r, x * r ∈ L₂) → x * f = x → x = 0 := by
    intro x hx1 hx2 hxf
    refine (eq_zero_or_eq_zero h11 hFPF he hb hxf hei.eq fun r => ?_).resolve_right he.ne_zero
    have hmI := hproj hI _ (hx1 r)
    have hmK := hproj hK _ (hx2 r)
    exact hIK _ hmI hmK
  rcases split_cyclic hFPF he hb h1 h2 hF with h | h
  · exact Or.inl fun y hy => by rw [← hI y hy]; exact h y (Submodule.mem_sup_left hy)
  · exact Or.inr fun y hy => by rw [← hK y hy]; exact h y (Submodule.mem_sup_left hy)

include h11 hFPF in
/-- **`eRe` is a left chain ring**: for `a, b ∈ R e` with `e a = a`, `e b = b`, one of `a, b` is a
left multiple of the other.  (`Ra + Rb × R(1-f)` is faithful, so `R e` splits off `Ra + Rb`;
uniformity of `R e` makes `Ra + Rb ≅ R e`, and locality of `eRe` picks a generator.) -/
theorem corner_chain {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) {a b : R}
    (hea : e * a = a) (hae : a * e = a) (hbe : b * e = b) :
    (∃ d, a = d * b) ∨ (∃ d, b = d * a) := by
  have hei := he.isIdempotentElem
  by_cases ha0 : a = 0
  · exact Or.inl ⟨0, by rw [ha0, zero_mul]⟩
  by_cases hb0 : b = 0
  · exact Or.inr ⟨0, by rw [hb0, zero_mul]⟩
  set I : Ideal R := Ideal.span {a, b}
  have haI : a ∈ I := Ideal.subset_span (by simp)
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have hIe : ∀ y ∈ I, y * e = y := fun y hy => by
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hy
    rw [add_mul, mul_assoc, mul_assoc, hae, hbe]
  have hu := hb.idem.one_sub
  have hcen : ∀ x, x * (1 - f) = (1 - f) * x := fun x => by
    rw [mul_sub, sub_mul, hb.central x]; simp
  have heu : e * (1 - f) = 0 := by rw [mul_sub, mul_one, hb.mul_eq, sub_self]
  set M := ↥I × ↥(Ideal.span ({1 - f} : Set R))
  have : Module.Finite R ↥I := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    have h1 : ∀ s, r * s * a = 0 := fun s => by
      have := congrArg (fun m : M => (m.1 : R)) (hz (⟨s * a, I.mul_mem_left s haI⟩, 0))
      rw [mul_assoc]; exact this
    have h2 : r * f = r := by
      have := congrArg (fun m : M => (m.2 : R)) (hz (0, ⟨1 - f, Ideal.mem_span_singleton_self _⟩))
      change r * (1 - f) = 0 at this
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    exact (eq_zero_or_eq_zero h11 hFPF he hb h2 hea h1).resolve_right ha0
  obtain ⟨θ, ρ, hρθ⟩ := exists_split_of_trace he (exists_trace_eq_one (hFPF M inferInstance hF))
  rcases exists_split_prod he θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  swap
  · exact (not_split_central he hu hcen heu θ' ρ' h').elim
  -- `ρ'` is injective, by uniformity of `R e`
  have hinj : Function.Injective ρ' := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    rcases uniform h11 hFPF he hb (I := (LinearMap.ker ρ').map I.subtype)
        (K := (LinearMap.range θ').map I.subtype)
        (fun y hy => by obtain ⟨k, -, rfl⟩ := hy; exact hIe _ k.property)
        (fun y hy => by obtain ⟨k, -, rfl⟩ := hy; exact hIe _ k.property)
        (fun y hy1 hy2 => by
          obtain ⟨k₁, hk₁, rfl⟩ := hy1
          obtain ⟨k₂, ⟨z, rfl⟩, hk₂⟩ := hy2
          have hkk : θ' z = k₁ := Subtype.ext hk₂
          have hz0 : z = 0 := by
            rw [← h' z, hkk]; exact hk₁
          change (k₁ : R) = 0
          rw [← hkk, hz0, map_zero]; rfl) with h0 | h0
    · exact Subtype.ext (h0 _ ⟨k, hk, rfl⟩)
    · exfalso
      have hθ0 : θ' ⟨e, Ideal.mem_span_singleton_self e⟩ = 0 :=
        Subtype.ext (h0 _ ⟨θ' ⟨e, Ideal.mem_span_singleton_self e⟩, ⟨_, rfl⟩, rfl⟩)
      have := h' ⟨e, Ideal.mem_span_singleton_self e⟩
      rw [hθ0, map_zero] at this
      exact he.ne_zero (congrArg Subtype.val this).symm
  have hθρ : ∀ y, θ' (ρ' y) = y := fun y => hinj (h' (ρ' y))
  set g : R := (θ' ⟨e, Ideal.mem_span_singleton_self e⟩ : R) with hg
  have hrep : ∀ y : ↥I, (y : R) = (ρ' y : R) * g := fun y => by
    have := congrArg Subtype.val (apply_eq_smul hei θ' (ρ' y))
    rw [hθρ] at this
    exact this
  have hge : e * g = g := by
    have := congrArg Subtype.val (apply_eq_smul hei θ' ⟨e, Ideal.mem_span_singleton_self e⟩)
    exact this.symm
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (θ' ⟨e, Ideal.mem_span_singleton_self e⟩).property
  set a' : R := (ρ' ⟨a, haI⟩ : R)
  set b' : R := (ρ' ⟨b, hbI⟩ : R)
  have ha' : a' * e = a' := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (ρ' ⟨a,
    haI⟩).property
  have hb' : b' * e = b' := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (ρ' ⟨b,
    hbI⟩).property
  have hsum : e = p * a' + q * b' := by
    have hgI : θ' ⟨e, Ideal.mem_span_singleton_self e⟩ = p • (⟨a, haI⟩ : ↥I) + q • ⟨b, hbI⟩ :=
      Subtype.ext (by simp [smul_eq_mul, hpq])
    have := congrArg Subtype.val (h' ⟨e, Ideal.mem_span_singleton_self e⟩)
    rw [hgI, map_add, map_smul, map_smul] at this
    exact this.symm
  have hsum' : e = e * p * a' + e * q * b' := by
    calc e = e * e := hei.eq.symm
      _ = e * (p * a' + q * b') := by nth_rewrite 2 [hsum]; rfl
      _ = _ := by rw [mul_add, mul_assoc, mul_assoc]
  have hc1 : ∀ z w : R, w * e = w → e * (e * z * w) = e * z * w := fun z w _ => by
    rw [← mul_assoc, ← mul_assoc, hei.eq]
  have hc2 : ∀ z w : R, w * e = w → e * z * w * e = e * z * w := fun z w hw => by
    rw [mul_assoc, hw]
  have ha_eq : a = a' * g := hrep ⟨a, haI⟩
  have hb_eq : b = b' * g := hrep ⟨b, hbI⟩
  rcases he.mem_jacobson_or_isUnit _ (hc1 p a' ha') (hc2 p a' ha') with hJ1 | ⟨w, -, -, -, hw⟩
  · rcases he.mem_jacobson_or_isUnit _ (hc1 q b' hb') (hc2 q b' hb') with hJ2 | ⟨w, -, -, -, hw⟩
    · exact absurd (hsum' ▸ Ideal.add_mem _ hJ1 hJ2) he.not_mem_jacobson
    · left
      refine ⟨a' * (w * e * q), ?_⟩
      have : g = w * e * q * b := by
        calc g = e * g := hge.symm
          _ = w * (e * q * b') * g := by rw [hw]
          _ = w * e * q * (b' * g) := by noncomm_ring
          _ = w * e * q * b := by rw [← hb_eq]
      rw [ha_eq, this]; noncomm_ring
  · right
    refine ⟨b' * (w * e * p), ?_⟩
    have : g = w * e * p * a := by
      calc g = e * g := hge.symm
        _ = w * (e * p * a') * g := by rw [hw]
        _ = w * e * p * (a' * g) := by noncomm_ring
        _ = w * e * p * a := by rw [← ha_eq]
    rw [hb_eq, this]; noncomm_ring

end BlockPrime

/-! ### Chain domains are left semihereditary -/

/-- A subsingleton left ideal is projective. -/
theorem projective_of_subsingleton {D : Type u} [Ring D] (I : Ideal D) [Subsingleton I] :
    Module.Projective D I :=
  Module.Projective.of_split (0 : I →ₗ[D] (Fin 0 → D)) 0
    (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- **A left chain domain is left semihereditary**: every f.g. left ideal is principal, hence
`0` or free of rank one. -/
theorem P71_left_of_chain_domain {D : Type u} [Ring D]
    (hdom : ∀ a b : D, a * b = 0 → a = 0 ∨ b = 0)
    (hch : ∀ a b : D, (∃ d, a = d * b) ∨ (∃ d, b = d * a)) : P71.left D := by
  classical
  intro I hI
  obtain ⟨s, rfl⟩ := hI
  have hprin : ∀ t : Finset D, ∃ g, Ideal.span (t : Set D) = Ideal.span {g} := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a t _ ih =>
      obtain ⟨g, hg⟩ := ih
      rw [Finset.coe_insert, Ideal.span_insert, hg]
      rcases hch a g with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · exact ⟨g, sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mul_mem_left _ d (Ideal.mem_span_singleton_self g))))⟩
      · exact ⟨a, sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mul_mem_left _ d (Ideal.mem_span_singleton_self a))))⟩
  obtain ⟨g, hg⟩ := hprin s
  change Module.Projective D ↥(Ideal.span (s : Set D))
  rw [hg]
  by_cases hg0 : g = 0
  · subst hg0
    have : Subsingleton ↥(Ideal.span ({0} : Set D)) := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance
    exact projective_of_subsingleton _
  · let φ : D →ₗ[D] ↥(Ideal.span ({g} : Set D)) :=
      (LinearMap.toSpanSingleton D D g).codRestrict _
        (fun r => Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self g))
    have hbij : Function.Bijective φ := by
      refine ⟨fun r₁ r₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
      · have h' : (r₁ - r₂) * g = 0 := by
          have : r₁ * g = r₂ * g := congrArg Subtype.val h
          rw [sub_mul, this, sub_self]
        exact sub_eq_zero.mp ((hdom _ _ h').resolve_right hg0)
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        exact ⟨r, rfl⟩
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective φ hbij)

section CornerRing

variable (h11 : P11 R) (hFPF : P79.{u}.left R)

include h11 hFPF in
/-- **The corner `eRe` of a local idempotent with a block is left semihereditary.** -/
theorem P71_left_corner {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f) :
    P71.left he.isIdempotentElem.Corner := by
  have hei := he.isIdempotentElem
  have hmem : ∀ x : hei.Corner, e * x.val = x.val ∧ x.val * e = x.val := fun x =>
    (Subsemigroup.mem_corner_iff hei).mp x.property
  refine P71_left_of_chain_domain (fun a b hab => ?_) (fun a b => ?_)
  · have h0 : a.val * b.val = 0 := congrArg Subtype.val hab
    rcases corner_mul_eq_zero h11 hFPF he hb (hmem a).2 (hmem b).1 h0 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · have hcorner : ∀ (d : R) (x y : hei.Corner), x.val = d * y.val →
        x = ⟨e * d * e, d, rfl⟩ * y := fun d x y hxy => by
      apply Subtype.ext
      change x.val = e * d * e * y.val
      rw [mul_assoc (e * d) e, (hmem y).1, ← (hmem x).1, hxy, mul_assoc]
    rcases corner_chain h11 hFPF he hb (hmem a).1 (hmem a).2 (hmem b).2 with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact Or.inl ⟨_, hcorner d a b hd⟩
    · exact Or.inr ⟨_, hcorner d b a hd⟩

end CornerRing

/-! ### Block uniqueness and assembly -/

/-- If `e'` lies in the block of `e`, the two blocks coincide. -/
theorem IsBlock.eq_of_mul_eq {e e' f f' : R} (he' : IsLocalIdempotent e')
    (he : IsLocalIdempotent e) (hb : IsBlock e f) (hb' : IsBlock e' f') (h : e' * f = e') :
    f = f' := by
  have he'T : e' ∈ TwoSidedIdeal.span ({e} : Set R) := h ▸ TwoSidedIdeal.mul_mem_left _ e' f hb.mem
  have hef' : e * f' = e := by
    rcases mul_central_eq_zero_or_eq he hb'.idem hb'.central with h0 | h1
    · exfalso
      have := mul_central_eq_zero hb'.central h0 e' he'T
      rw [hb'.mul_eq] at this
      exact he'.ne_zero this
    · exact h1
  have heT' : e ∈ TwoSidedIdeal.span ({e'} : Set R) :=
    hef' ▸ TwoSidedIdeal.mul_mem_left _ e f' hb'.mem
  have le1 : TwoSidedIdeal.span ({e} : Set R) ≤ TwoSidedIdeal.span {e'} :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr heT')
  have le2 : TwoSidedIdeal.span ({e'} : Set R) ≤ TwoSidedIdeal.span {e} :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr he'T)
  have h1 : (1 - f') * f = 0 := hb.ann _ fun t ht => by
    rw [mul_sub, mul_one, mul_central_eq_self hb'.central hb'.mul_eq t (le1 ht), sub_self]
  have h2 : (1 - f) * f' = 0 := hb'.ann _ fun t ht => by
    rw [mul_sub, mul_one, mul_central_eq_self hb.central hb.mul_eq t (le2 ht), sub_self]
  rw [sub_mul, one_mul, sub_eq_zero] at h1 h2
  rw [h1, hb.central f', ← h2]

/-- Two blocks are equal or orthogonal. -/
theorem IsBlock.eq_or_mul_eq_zero {e e' f f' : R} (he : IsLocalIdempotent e)
    (he' : IsLocalIdempotent e') (hb : IsBlock e f) (hb' : IsBlock e' f') :
    f = f' ∨ f * f' = 0 := by
  rcases mul_central_eq_zero_or_eq he hb'.idem hb'.central with h0 | h1
  · exact Or.inr (mul_central_eq_zero hb'.central h0 f hb.mem)
  · exact Or.inl (IsBlock.eq_of_mul_eq he he' hb' hb h1).symm

section Assembly

variable (h11 : P11 R) (hFPF : P79.{u}.left R)

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **The full corner of a block.**  For a local idempotent `e` in the block `f`, the element
`e' = e` of `fRf` is a full idempotent (`fRf e' fRf = fRf`) whose corner `e' (fRf) e'` is `eRe`. -/
theorem IsBlock.exists_full_corner {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f)
    (hf : IsIdempotentElem f) :
    ∃ (e' : hf.Corner) (he' : IsIdempotentElem e'),
      TwoSidedIdeal.span ({e'} : Set hf.Corner) = ⊤ ∧
        Nonempty (he'.Corner ≃+* he.isIdempotentElem.Corner) := by
  have hei := he.isIdempotentElem
  have hfe : f * e = e := by rw [← hb.central e, hb.mul_eq]
  have hfef : f * e * f = e := by rw [hfe, hb.mul_eq]
  set e' : hf.Corner := ⟨e, e, hfef⟩
  have he' : IsIdempotentElem e' := Subtype.ext hei.eq
  -- the compression `r ↦ f r f` is a ring hom onto the block
  let ψ : R →+* hf.Corner :=
    { toFun r := ⟨f * r * f, r, rfl⟩
      map_one' := Subtype.ext (by change f * 1 * f = f; rw [mul_one, hf.eq])
      map_mul' r s := Subtype.ext (by
        change f * (r * s) * f = f * r * f * (f * s * f)
        symm
        calc f * r * f * (f * s * f) = f * r * (f * f) * s * f := by noncomm_ring
          _ = f * r * (f * s) * f := by rw [hf.eq]; noncomm_ring
          _ = f * r * (s * f) * f := by rw [hb.central s]
          _ = f * (r * s) * (f * f) := by noncomm_ring
          _ = f * (r * s) * f := by rw [hf.eq])
      map_zero' := Subtype.ext (by change f * 0 * f = 0; simp)
      map_add' r s := Subtype.ext (by
        change f * (r + s) * f = f * r * f + f * s * f
        rw [mul_add, add_mul]) }
  have hfull : TwoSidedIdeal.span ({e'} : Set hf.Corner) = ⊤ := by
    have hle : TwoSidedIdeal.span ({e} : Set R) ≤ (TwoSidedIdeal.span {e'}).comap ψ := by
      refine TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      have : ψ e = e' := Subtype.ext hfef
      rw [this]; exact TwoSidedIdeal.subset_span rfl
    have h1 := hle hb.mem
    rw [TwoSidedIdeal.mem_comap] at h1
    have : ψ f = 1 := Subtype.ext (by change f * f * f = f; rw [hf.eq, hf.eq])
    rw [this] at h1
    exact (TwoSidedIdeal.one_mem_iff _).mp h1
  -- `e' (fRf) e' ≅ eRe`
  have hmem' : ∀ y : he'.Corner, e * y.val.val = y.val.val ∧ y.val.val * e = y.val.val := fun y =>
    by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he').mp y.property
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hmemf : ∀ z : hei.Corner, f * z.val * f = z.val := fun z => by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hei).mp z.property
    calc f * z.val * f = f * (e * z.val * e) * f := by rw [h1, h2]
      _ = (f * e) * z.val * (e * f) := by noncomm_ring
      _ = z.val := by rw [hfe, hb.mul_eq, h1, h2]
  let ι : he'.Corner ≃+* hei.Corner :=
    { toFun y := ⟨y.val.val, (Subsemigroup.mem_corner_iff hei).mpr (hmem' y)⟩
      invFun z := ⟨⟨z.val, z.val, hmemf z⟩, (Subsemigroup.mem_corner_iff he').mpr
        ⟨Subtype.ext ((Subsemigroup.mem_corner_iff hei).mp z.property).1,
          Subtype.ext ((Subsemigroup.mem_corner_iff hei).mp z.property).2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  exact ⟨e', he', hfull, ⟨ι⟩⟩

include h11 hFPF in
attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **A block is left semihereditary**: it is Morita equivalent to its full corner `eRe`, a left
chain domain. -/
theorem P71_left_block {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f)
    (hf : IsIdempotentElem f) : P71.left hf.Corner := by
  have hcorner := P71_left_corner h11 hFPF he hb
  obtain ⟨e', he', hfull, ⟨ι⟩⟩ := IsBlock.exists_full_corner he hb hf
  have h1 : P71.left he'.Corner := P71.well_defined ι.symm hcorner
  exact MP1_P71 (Corner.corner_isMoritaEquivalent he' hfull).symm h1

include h11 hFPF in
/-- **Block decomposition.**  A nontrivial semiperfect semiprime left FPF ring is a finite product
of blocks: a complete orthogonal family of central idempotents `x ∈ S`, each the block of some
local idempotent. -/
theorem exists_isBlock_decomposition [Nontrivial R] (h25 : P25 R) :
    ∃ S : Finset R, CompleteOrthogonalIdempotents (fun x : S => x.val) ∧
      (∀ x : S, IsMulCentral x.val) ∧ Nonempty S ∧
        ∀ x : S, ∃ e : R, IsLocalIdempotent e ∧ IsBlock e x.val := by
  classical
  -- a complete orthogonal family of local idempotents
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_isArtinianRing_quotient h25.1
  obtain ⟨l, hprim, hpair, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  have hloc : ∀ a ∈ l, IsLocalIdempotent a := fun a ha =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha)
  let ε : Fin l.length → R := fun i => l[i]
  have hsum : ∑ i, ε i = 1 := by
    change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  have hlocε : ∀ i, IsLocalIdempotent (ε i) := fun i => hloc _ (List.getElem_mem _)
  have hcoi : CompleteOrthogonalIdempotents ε := by
    refine ⟨⟨fun i => (hlocε i).isIdempotentElem, fun i j hij => ?_⟩, hsum⟩
    rw [List.pairwise_iff_getElem] at hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hpair i j i.isLt j.isLt h).1
    · exact (hpair j i j.isLt i.isLt h).2
  -- the blocks
  choose F hF using fun i => exists_isBlock h11 hFPF hcoi hlocε (hlocε i)
  set S : Finset R := Finset.univ.image F with hSdef
  have hS : ∀ x ∈ S, ∃ i, F i = x := fun x hx => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, hi⟩
  have hFS : ∀ i, F i ∈ S := fun i => Finset.mem_image_of_mem F (Finset.mem_univ i)
  have hFc : ∀ i j, F i ≠ F j → F i * ε j = 0 := fun i j hij => by
    rcases IsBlock.eq_or_mul_eq_zero (hlocε i) (hlocε j) (hF i) (hF j) with h | h
    · exact absurd h hij
    · rw [← (hF j).mul_eq, (hF j).central, ← mul_assoc, h, zero_mul]
  have hE : CompleteOrthogonalIdempotents (fun x : S => x.val) := by
    refine ⟨⟨fun x => ?_, fun x y hxy => ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := hS x.val x.property; rw [← hi]; exact (hF i).idem
    · obtain ⟨i, hi⟩ := hS x.val x.property
      obtain ⟨j, hj⟩ := hS y.val y.property
      rcases IsBlock.eq_or_mul_eq_zero (hlocε i) (hlocε j) (hF i) (hF j) with h | h
      · exact absurd (Subtype.ext (hi ▸ hj ▸ h)) hxy
      · rw [← hi, ← hj, h]
    · rw [Finset.sum_coe_sort S (fun x => x)]
      calc ∑ x ∈ S, x = ∑ x ∈ S, x * ∑ j, ε j := by rw [hsum]; simp
        _ = ∑ j, ∑ x ∈ S, x * ε j := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
        _ = ∑ j, ε j := Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_eq_single (F j)]
          · rw [← (hF j).central, (hF j).mul_eq]
          · intro x hx hxj
            obtain ⟨i, rfl⟩ := hS x hx
            exact hFc i j hxj
          · intro h; exact absurd (hFS j) h
        _ = 1 := hsum
  have hcen : ∀ x : S, IsMulCentral x.val := fun x =>
    Semigroup.mem_center_iff.mpr fun g => by
      obtain ⟨i, hi⟩ := hS x.val x.property; rw [← hi]; exact (hF i).central g
  have hne : Nonempty S := by
    have : Nonempty (Fin l.length) := by
      rw [← not_isEmpty_iff]
      intro h
      have h' := hsum
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h'
      exact zero_ne_one h'
    obtain ⟨i⟩ := this
    exact ⟨⟨F i, hFS i⟩⟩
  refine ⟨S, hE, hcen, hne, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hS x.val x.property
  exact ⟨ε i, hlocε i, hi ▸ hF i⟩

include h11 hFPF in
/-- **Faith–Page 3.25 (left-handed core).**  A semiperfect semiprime left FPF ring is left
semihereditary. -/
theorem P71_left (h25 : P25 R) : P71.left R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro I _
    exact projective_of_subsingleton I
  obtain ⟨S, hE, hcen, hne, hblk⟩ := exists_isBlock_decomposition h11 hFPF h25
  have hblock : ∀ x : S, P71.left (hE.idem x).Corner := fun x => by
    obtain ⟨e, he, hb⟩ := hblk x
    exact P71_left_block h11 hFPF he hb (hE.idem x)
  have hpi := MP5_P71 (ι := S) (fun x => (hE.idem x).Corner) hblock
  exact P71.well_defined (hE.ringEquivOfIsMulCentral hcen).symm hpi

end Assembly

end SPFPF

end DartLean
