/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Socle.Brauer
public import LeanPool.Dart.Proofs.Injectivity.NakayamaPermutation
public import LeanPool.Dart.Proofs.ChainConditions.JonahACCP
public import TauCeti.RingTheory.Ideal.Operations

/-! # Distributive rings: local corners and a nilpotent radical

A left distributive ring with `R ⧸ J(R)` semisimple and `J(R)` T-nilpotent on either side has
nilpotent radical, proved by working in the corners `e R e` at local idempotents.

* `exists_mul_mem_span_of_distrib`: Stephenson's criterion (W. Stephenson, *Modules whose
  lattice of submodules is distributive*, Proc. LMS 28 (1974)): for `x y` there is `c` with
  `c * y ∈ R x` and `(1 - c) * x ∈ R y`.
* `corner_comparable`: a local corner of a left distributive ring is a chain ring.
* `IsRightTNilpotent`, `eq_bot_of_le_mul_left`, `eq_bot_of_le_mul_right`: right T-nilpotence
  and the two Nakayama forms.
* `cornerRad`, `exists_cornerRad_pow_eq_bot`: the ideal `R e J(R) e R` is nilpotent for local `e`.
* `isNilpotent_jacobson_of_cornerRad`: a finite orthogonal sum of idempotents with nilpotent
  corner radicals gives nilpotent `J(R)`.
* `exists_local_idempotents`: a complete family of local idempotents lifted from `R ⧸ J(R)`.
* `isNilpotent_jacobson_of_distrib`: the combined result, for T-nilpotence on either side.

`isNilpotent_jacobson_of_distrib` is the full content of DART `LOG_000226` for all four
combinations of sides; it serves the perfect (`P82`) and semiprimary properties.
-/

@[expose] public section

universe u

namespace DartLean

section Stephenson

variable {R : Type u} [Ring R]

/-- **Stephenson's criterion for a distributive lattice of left ideals** (W. Stephenson, *Modules
whose lattice of submodules is distributive*, Proc. LMS 28 (1974)): for all `x y : R` there is a
`c : R` with `c * y ∈ R x` and `(1 - c) * x ∈ R y`; equivalently `(Rx : y) + (Ry : x) = R`.

Apply distributivity to `Rx`, `Ry`, `R(x+y)`: since `x ∈ Ry ⊔ R(x+y)`, one gets
`Rx = (Rx ⊓ Ry) ⊔ (Rx ⊓ R(x+y))`, so `x = a * y + c * (x + y)` with `a * y ∈ Rx`; then
`(1 - c) * x = (a + c) * y ∈ Rx ⊓ Ry`, and `c * y = (a + c) * y - a * y ∈ Rx`. -/
theorem exists_mul_mem_span_of_distrib
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) (x y : R) :
    ∃ c : R, c * y ∈ Ideal.span ({x} : Set R) ∧ (1 - c) * x ∈ Ideal.span ({y} : Set R) := by
  classical
  set X : Ideal R := Ideal.span {x} with hX
  set Y : Ideal R := Ideal.span {y} with hY
  set Z : Ideal R := Ideal.span {x + y} with hZ
  have hxX : x ∈ X := Ideal.mem_span_singleton_self x
  have hle : X ≤ Y ⊔ Z := by
    rw [hX, Ideal.span_le, Set.singleton_subset_iff]
    have h1 : x = (x + y) - y := by abel
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hkey := hd X Y Z
  rw [inf_eq_left.mpr hle] at hkey
  have hxmem : x ∈ (X ⊓ Y) ⊔ (X ⊓ Z) := hkey ▸ hxX
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv.2
  rw [smul_eq_mul] at ha hc
  have hxeq : x = a * y + c * (x + y) := by rw [ha, hc]; exact huv.symm
  have hac : (1 - c) * x = (a + c) * y := by
    linear_combination (norm := noncomm_ring) hxeq
  refine ⟨c, ?_, ?_⟩
  · have h1 : c * y = (1 - c) * x - a * y := by
      rw [hac]; noncomm_ring
    rw [h1]
    refine Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hxX) ?_
    rw [ha]; exact hu.1
  · rw [hac]
    exact Submodule.mem_span_singleton.mpr ⟨a + c, rfl⟩

end Stephenson

section Corner

variable {R : Type u} [Ring R] {e : R}

/-- One of `a`, `e - a` is invertible in the corner `eRe`, for a local idempotent `e`. -/
theorem exists_corner_inv_or (he : IsLocalIdempotent e) {a : R} (hea : e * a = a)
    (hae : a * e = a) :
    (∃ b : R, e * b = b ∧ b * e = b ∧ b * a = e) ∨
      (∃ b : R, e * b = b ∧ b * e = b ∧ b * (e - a) = e) := by
  rcases he.mem_jacobson_or_isUnit a hea hae with h | ⟨b, hb1, hb2, _, hb4⟩
  · obtain ⟨b, h1, h2, _, h4⟩ :=
      exists_corner_inv_sub_of_mem_jacobson he.isIdempotentElem hea hae h
    exact Or.inr ⟨b, h1, h2, h4⟩
  · exact Or.inl ⟨b, hb1, hb2, hb4⟩

/-- **A local corner of a left distributive ring is a chain ring**: any two elements of `eRe` are
comparable for divisibility inside the corner.

By Stephenson's criterion `c * y ∈ Rx` and `(1 - c) * x ∈ Ry`; the corner elements `e c e` and
`e - e c e` sum to `e`, so — `eRe` being local — one of them is invertible in `eRe`, and inverting
it turns the corresponding membership into an honest factorisation inside the corner. -/
theorem corner_comparable (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (he : IsLocalIdempotent e) {x y : R}
    (hex : e * x = x) (hey : e * y = y) :
    (∃ u : R, e * u = u ∧ u * e = u ∧ y = u * x) ∨
      (∃ u : R, e * u = u ∧ u * e = u ∧ x = u * y) := by
  obtain ⟨c, hcy, hcx⟩ := exists_mul_mem_span_of_distrib hd x y
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcy
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hcx
  rw [smul_eq_mul] at hr hs
  set a : R := e * c * e with ha
  have hidem : e * e = e := he.isIdempotentElem
  have hea : e * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hidem]
  have hae : a * e = a := by rw [ha, mul_assoc, hidem]
  rcases exists_corner_inv_or he hea hae with ⟨b, hb1, hb2, hb3⟩ | ⟨b, hb1, hb2, hb3⟩
  · -- `a` is invertible in the corner: `y = b * (e r e) * x`
    refine Or.inl ⟨b * (e * r * e), ?_, ?_, ?_⟩
    · rw [← mul_assoc, hb1]
    · calc b * (e * r * e) * e = b * (e * r * (e * e)) := by noncomm_ring
        _ = b * (e * r * e) := by rw [hidem]
    · have h1 : a * y = e * (c * y) := by rw [ha, mul_assoc, mul_assoc, hey]
      have h2 : (e * r * e) * x = e * (r * x) := by rw [mul_assoc, mul_assoc, hex]
      have hay : a * y = (e * r * e) * x := by rw [h1, h2, hr]
      calc y = e * y := hey.symm
        _ = (b * a) * y := by rw [hb3]
        _ = b * (a * y) := by rw [mul_assoc]
        _ = b * ((e * r * e) * x) := by rw [hay]
        _ = b * (e * r * e) * x := (mul_assoc _ _ _).symm
  · -- `e - a` is invertible in the corner: `x = b * (e s e) * y`
    refine Or.inr ⟨b * (e * s * e), ?_, ?_, ?_⟩
    · rw [← mul_assoc, hb1]
    · calc b * (e * s * e) * e = b * (e * s * (e * e)) := by noncomm_ring
        _ = b * (e * s * e) := by rw [hidem]
    · have hax2 : a * x = e * (c * x) := by rw [ha, mul_assoc, mul_assoc, hex]
      have h1 : (e - a) * x = e * ((1 - c) * x) := by
        calc (e - a) * x = e * x - a * x := by noncomm_ring
          _ = e * x - e * (c * x) := by rw [hax2]
          _ = e * ((1 - c) * x) := by noncomm_ring
      have h2 : (e * s * e) * y = e * (s * y) := by rw [mul_assoc, mul_assoc, hey]
      have hax : (e - a) * x = (e * s * e) * y := by rw [h1, h2, hs]
      calc x = e * x := hex.symm
        _ = (b * (e - a)) * x := by rw [hb3]
        _ = b * ((e - a) * x) := by rw [mul_assoc]
        _ = b * ((e * s * e) * y) := by rw [hax]
        _ = b * (e * s * e) * y := (mul_assoc _ _ _).symm

end Corner

section RightTNilpotent

variable {R : Type u} [Ring R]

/-- **Right T-nilpotence** of an ideal, spelled with reversed products: every sequence `f` in `J`
has `f n * ⋯ * f 1 * f 0 = 0` for some `n`. This is `IsLeftTNilpotent` read in `Rᵐᵒᵖ`, which is
exactly the second conjunct of `P82.right`. -/
def IsRightTNilpotent (J : Ideal R) : Prop :=
  ∀ f : ℕ → R, (∀ i, f i ∈ J) → ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).reverse.prod = 0

/-- `P82.right`'s T-nilpotence conjunct, transported from `Rᵐᵒᵖ` to `R`. -/
theorem isRightTNilpotent_jacobson_of_op (R : Type u) [Ring R]
    (h : IsLeftTNilpotent (Ring.jacobson Rᵐᵒᵖ)) : IsRightTNilpotent (Ring.jacobson R) := by
  intro g hg
  obtain ⟨n, hn⟩ := h (fun i => MulOpposite.op (g i))
    (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hg i))
  refine ⟨n, ?_⟩
  have hu : ((List.ofFn (fun i : Fin (n + 1) => MulOpposite.op (g i))).prod).unop = 0 := by
    rw [hn]; simp
  rw [MulOpposite.unop_list_prod, List.map_ofFn] at hu
  simpa using hu

/-- Left T-nilpotence of `J(R)` is right T-nilpotence of `J(Rᵐᵒᵖ)`. -/
theorem isRightTNilpotent_jacobson_mulOpposite (R : Type u) [Ring R]
    (h : IsLeftTNilpotent (Ring.jacobson R)) : IsRightTNilpotent (Ring.jacobson Rᵐᵒᵖ) := by
  intro f hf
  obtain ⟨n, hn⟩ := h (fun i => (f i).unop)
    (fun i => TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hf i))
  refine ⟨n, ?_⟩
  have hu : ((List.ofFn (fun i : Fin (n + 1) => f i)).reverse.prod).unop = 0 := by
    rw [MulOpposite.unop_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn]
    simpa using hn
  rw [← MulOpposite.unop_eq_zero_iff]
  exact hu

theorem IsRightTNilpotent.isNilpotent {J : Ideal R} (hT : IsRightTNilpotent J) {a : R}
    (ha : a ∈ J) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := hT (fun _ => a) (fun _ => ha)
  exact ⟨n + 1, by simpa [pow_succ] using hn⟩

/-- **Nakayama, ideal form, left T-nilpotent case**: `D ≤ J * D` forces `D = ⊥`. -/
theorem eq_bot_of_le_mul_left {J D : Ideal R} (hT : IsLeftTNilpotent J) (h : D ≤ J * D) : D = ⊥ :=
  eq_of_le_sup_smul hT bot_le (by rw [bot_sup_eq, Ideal.smul_eq_mul]; exact h)

/-- **Nakayama, ideal form, right T-nilpotent case**: `D ≤ D * J` forces `D = ⊥`.

Mirror of `eq_bot_of_le_mul_left`, proved elementwise (a right ideal would be needed to reuse the
module-theoretic version): from `z * r ≠ 0` with `z ∈ D` one extracts `z' ∈ D` and `j ∈ J` with
`z' * (j * r) ≠ 0`, and iterating produces a sequence in `J` all of whose reversed products are
nonzero. -/
theorem eq_bot_of_le_mul_right {J D : Ideal R} (hT : IsRightTNilpotent J) (h : D ≤ D * J) :
    D = ⊥ := by
  classical
  by_contra hne
  obtain ⟨z₀, hz₀D, hz₀⟩ := Submodule.ne_bot_iff D |>.mp hne
  have step : ∀ p : R × R, p.1 ∈ D → p.1 * p.2 ≠ 0 →
      ∃ q : R × R, q.1 ∈ D ∧ ∃ j ∈ J, q.2 = j * p.2 ∧ q.1 * q.2 ≠ 0 := by
    rintro ⟨z, r⟩ hzD hzr
    have hz : z ∈ D * J := h hzD
    have key : ∀ w ∈ D * J, w * r = 0 ∨
        ∃ q : R × R, q.1 ∈ D ∧ ∃ j ∈ J, q.2 = j * r ∧ q.1 * q.2 ≠ 0 := by
      intro w hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro a ha b hb
        by_cases hab : a * (b * r) = 0
        · exact Or.inl (by rw [mul_assoc]; exact hab)
        · exact Or.inr ⟨(a, b * r), ha, b, hb, rfl, hab⟩
      · rintro w₁ w₂ (h₁ | h₁) (h₂ | h₂)
        · exact Or.inl (by rw [add_mul, h₁, h₂, add_zero])
        · exact Or.inr h₂
        · exact Or.inr h₁
        · exact Or.inr h₁
    exact (key z hz).resolve_left hzr
  choose q hqD j hjJ hq2 hq using fun p : {p : R × R // p.1 ∈ D ∧ p.1 * p.2 ≠ 0} =>
    step p.val p.property.1 p.property.2
  set next : {p : R × R // p.1 ∈ D ∧ p.1 * p.2 ≠ 0} → {p : R × R // p.1 ∈ D ∧ p.1 * p.2 ≠ 0} :=
    fun p => ⟨q p, hqD p, hq p⟩ with hnext
  set p₀ : {p : R × R // p.1 ∈ D ∧ p.1 * p.2 ≠ 0} := ⟨(z₀, 1), hz₀D, by simpa using hz₀⟩ with hp₀
  set seq : ℕ → {p : R × R // p.1 ∈ D ∧ p.1 * p.2 ≠ 0} := fun n => next^[n] p₀ with hseq
  set f : ℕ → R := fun n => j (seq n) with hf
  have hfJ : ∀ i, f i ∈ J := fun i => hjJ (seq i)
  have hstep : ∀ n, ((seq (n + 1)).val).2 = f n * ((seq n).val).2 := by
    intro n
    rw [hseq]
    simp only [Function.iterate_succ_apply', hnext, hf, hseq]
    exact hq2 _
  have hzero : ((seq 0).val).2 = 1 := by rw [hseq]; simp [hp₀]
  have hprod : ∀ n : ℕ,
      ((seq (n + 1)).val).2 = (List.ofFn (fun i : Fin (n + 1) => f i)).reverse.prod := by
    intro n
    induction n with
    | zero => rw [hstep 0, hzero, mul_one]; simp
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => f i)).reverse.prod
          = f (n + 1) * (List.ofFn (fun i : Fin (n + 1) => f i)).reverse.prod := by
        rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton]
        simp
      rw [hstep (n + 1), ih, hlast]
  obtain ⟨n, hn⟩ := hT f hfJ
  have := (seq (n + 1)).property.2
  rw [hprod n, hn, mul_zero] at this
  exact this rfl

end RightTNilpotent

section CornerNilpotent

variable {R : Type u} [Ring R] {e : R}

/-- `cornerRad R e = R e · J(R) · e R`, the left ideal of `R` generated by the radical `e J(R) e`
of the corner ring `e R e`. Its powers are `span` of the products of the corresponding number of
elements of `e J(R) e` (the idempotent `e` absorbs the interleaved scalars). -/
def cornerRad (R : Type u) [Ring R] (e : R) : Ideal R :=
  Ideal.span {e} * Ring.jacobson R * Ideal.span {e}

theorem cornerRad_def (R : Type u) [Ring R] (e : R) :
    cornerRad R e = Ideal.span {e} * Ring.jacobson R * Ideal.span {e} := rfl

theorem mem_cornerRad {a : R} (ha : a ∈ Ring.jacobson R) : e * a * e ∈ cornerRad R e :=
  Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) ha)
    (Ideal.mem_span_singleton_self e)

theorem mem_cornerRad' {y : R} (hey : e * y = y) (hye : y * e = y)
    (hy : y ∈ Ring.jacobson R) : y ∈ cornerRad R e := by
  have h := mem_cornerRad (e := e) hy
  rwa [hey, hye] at h

theorem cornerRad_le {K : Ideal R} (h : ∀ a ∈ Ring.jacobson R, e * a * e ∈ K) :
    cornerRad R e ≤ K := by
  rw [cornerRad, Ideal.mul_le]
  intro p hp s hs
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hs
  rw [smul_eq_mul] at ht
  refine Submodule.mul_induction_on (C := fun z => z * s ∈ K) hp ?_ ?_
  · intro u hu b hb
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hu
    rw [smul_eq_mul] at hv
    have hrw : u * b * s = v * (e * (b * t) * e) := by
      rw [← hv, ← ht]; noncomm_ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ (h _ (Ideal.mul_mem_right _ _ hb))
  · intro p₁ p₂ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂

theorem cornerRad_le_jacobson : cornerRad R e ≤ Ring.jacobson R :=
  cornerRad_le fun _ ha => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha)

/-- **The radical of a local corner of a left distributive perfect ring is nilpotent.**

`e R e` is a chain ring (`corner_comparable`), so if `e J e` is not contained in its own square one
can pick `x` in the difference and `e J e = (e R e) x` follows; the T-nilpotence of `J(R)` makes
`x` nilpotent, and `(R e J e R)ᵏ ⊆ R xᵏ` because `x (e R e) ⊆ (e R e) x`. If instead `e J e` *is*
contained in its square, Nakayama for a T-nilpotent radical kills it outright. -/
theorem exists_cornerRad_pow_eq_bot
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) (he : IsLocalIdempotent e)
    (hT : IsLeftTNilpotent (Ring.jacobson R) ∨ IsRightTNilpotent (Ring.jacobson R)) :
    ∃ m : ℕ, (cornerRad R e) ^ m = ⊥ := by
  classical
  have hidem : e * e = e := he.isIdempotentElem
  by_cases hsq : ∀ a ∈ Ring.jacobson R, e * a * e ∈ cornerRad R e * cornerRad R e
  · -- `D ≤ D * D`: Nakayama kills `D`
    have hle : cornerRad R e ≤ cornerRad R e * cornerRad R e := cornerRad_le hsq
    have hbot : cornerRad R e = ⊥ := by
      rcases hT with hL | hR
      · exact eq_bot_of_le_mul_left hL
          (hle.trans (mul_le_mul' cornerRad_le_jacobson le_rfl))
      · exact eq_bot_of_le_mul_right hR
          (hle.trans (mul_le_mul' le_rfl cornerRad_le_jacobson))
    exact ⟨1, by rw [Submodule.pow_one, hbot]⟩
  · push Not at hsq
    obtain ⟨a, haJ, hax⟩ := hsq
    set x : R := e * a * e with hxdef
    have hxJ : x ∈ Ring.jacobson R := by
      rw [hxdef]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ haJ)
    have hex : e * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hidem]
    have hxe : x * e = x := by rw [hxdef, mul_assoc, hidem]
    -- every element of the corner radical is an `e R e`-multiple of `x`
    have hgen : ∀ y : R, e * y = y → y * e = y → y ∈ Ring.jacobson R →
        ∃ u : R, e * u = u ∧ u * e = u ∧ y = u * x := by
      intro y hey hye hyJ
      rcases corner_comparable hd he hex hey with h | ⟨u, hu1, hu2, hxu⟩
      · exact h
      · by_cases huJ : u ∈ Ring.jacobson R
        · exact absurd (hxu ▸ Ideal.mul_mem_mul (mem_cornerRad' hu1 hu2 huJ)
            (mem_cornerRad' hey hye hyJ)) hax
        · rcases he.mem_jacobson_or_isUnit u hu1 hu2 with h' | ⟨v, hv1, hv2, _, hv4⟩
          · exact absurd h' huJ
          · refine ⟨v, hv1, hv2, ?_⟩
            calc y = e * y := hey.symm
              _ = (v * u) * y := by rw [hv4]
              _ = v * (u * y) := by rw [mul_assoc]
              _ = v * x := by rw [← hxu]
    -- `x` commutes past the corner: `x * v = w * x`
    have hpush : ∀ v : R, e * v = v → v * e = v →
        ∃ w : R, e * w = w ∧ w * e = w ∧ x * v = w * x := by
      intro v hv1 hv2
      refine hgen (x * v) ?_ ?_ (Ideal.mul_mem_right _ _ hxJ)
      · rw [← mul_assoc, hex]
      · rw [mul_assoc, hv2]
    have hpowe : ∀ k : ℕ, x ^ (k + 1) * e = x ^ (k + 1) := by
      intro k
      rw [pow_succ, mul_assoc, hxe]
    have hpushk : ∀ k : ℕ, ∀ v : R, e * v = v → v * e = v →
        ∃ w : R, e * w = w ∧ w * e = w ∧ x ^ k * v = w * x ^ k := by
      intro k
      induction k with
      | zero => intro v hv1 hv2; exact ⟨v, hv1, hv2, by simp⟩
      | succ k ih =>
        intro v hv1 hv2
        obtain ⟨w, hw1, hw2, hw⟩ := hpush v hv1 hv2
        obtain ⟨w', hw'1, hw'2, hw'⟩ := ih w hw1 hw2
        refine ⟨w', hw'1, hw'2, ?_⟩
        calc x ^ (k + 1) * v = x ^ k * (x * v) := by rw [pow_succ, mul_assoc]
          _ = x ^ k * (w * x) := by rw [hw]
          _ = (x ^ k * w) * x := by rw [mul_assoc]
          _ = (w' * x ^ k) * x := by rw [hw']
          _ = w' * x ^ (k + 1) := by rw [pow_succ, mul_assoc]
    have hDspan : cornerRad R e ≤ Ideal.span {x} := by
      refine cornerRad_le fun b hb => ?_
      obtain ⟨u, _, _, hu⟩ := hgen (e * b * e) (by rw [← mul_assoc, ← mul_assoc, hidem])
        (by rw [mul_assoc, hidem]) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hb))
      rw [hu]
      exact Submodule.mem_span_singleton.mpr ⟨u, rfl⟩
    have hpow : ∀ k : ℕ, cornerRad R e ^ (k + 1) ≤ Ideal.span {x ^ (k + 1)} := by
      intro k
      induction k with
      | zero =>
        rw [Submodule.pow_one, pow_one]
        exact hDspan
      | succ k ih =>
        refine le_trans (le_of_eq (Submodule.pow_succ _)) ?_
        refine le_trans (mul_le_mul' ih hDspan) ?_
        rw [Ideal.mul_le]
        intro p hp s hs
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hs
        rw [smul_eq_mul] at hc ht
        obtain ⟨w, _, _, hw⟩ := hpushk (k + 1) (e * t * e)
          (by rw [← mul_assoc, ← mul_assoc, hidem]) (by rw [mul_assoc, hidem])
        refine Submodule.mem_span_singleton.mpr ⟨c * w, ?_⟩
        rw [smul_eq_mul]
        calc c * w * x ^ (k + 1 + 1) = (c * (w * x ^ (k + 1))) * x := by
              rw [pow_succ]; noncomm_ring
          _ = (c * (x ^ (k + 1) * (e * t * e))) * x := by rw [hw]
          _ = (c * (x ^ (k + 1) * e)) * (t * (e * x)) := by noncomm_ring
          _ = (c * x ^ (k + 1)) * (t * x) := by rw [hpowe k, hex]
          _ = p * s := by rw [← hc, ← ht]
    -- `x` is nilpotent
    obtain ⟨m, hm⟩ : IsNilpotent x := by
      rcases hT with hL | hR
      · exact hL.isNilpotent hxJ
      · exact hR.isNilpotent hxJ
    refine ⟨m + 1, le_antisymm ?_ bot_le⟩
    refine (hpow m).trans ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have : x ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
    simp [this]

end CornerNilpotent

section IdealArithmetic

variable {R : Type u} [Ring R]

/-- `R e · R e = R e` for an idempotent `e`. -/
theorem span_singleton_mul_self {e : R} (he : IsIdempotentElem e) :
    (Ideal.span {e} : Ideal R) * Ideal.span {e} = Ideal.span {e} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hr
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hs
    rw [smul_eq_mul] at ha hb
    refine Submodule.mem_span_singleton.mpr ⟨a * e * b, ?_⟩
    rw [smul_eq_mul, ← ha, ← hb]
    noncomm_ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : e * e ∈ (Ideal.span {e} : Ideal R) * Ideal.span {e} :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.mem_span_singleton_self e)
    rwa [he.eq] at this

/-- `(R e J e R)ᵏ⁺¹ · R e = (R e J e R)ᵏ⁺¹`. -/
theorem cornerRad_pow_mul_span {e : R} (he : IsIdempotentElem e) (k : ℕ) :
    (cornerRad R e) ^ (k + 1) * Ideal.span {e} = (cornerRad R e) ^ (k + 1) := by
  rw [Submodule.pow_succ]
  calc (cornerRad R e) ^ k * cornerRad R e * Ideal.span {e}
      = (cornerRad R e) ^ k *
        (Ideal.span {e} * Ring.jacobson R * (Ideal.span {e} * Ideal.span {e})) := by
        rw [cornerRad]; simp only [mul_assoc]
    _ = (cornerRad R e) ^ k * cornerRad R e := by
        rw [span_singleton_mul_self he, cornerRad]

/-- `(J R e J)ᵏ⁺² ≤ J · (R e J e R)ᵏ⁺¹ · J`: a product of `k + 2` elements of `J e J` contains
`k + 1` "corner" factors `e J e`. -/
theorem jacobson_span_pow_le {e : R} (he : IsIdempotentElem e) (k : ℕ) :
    (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) ^ (k + 2)
      ≤ Ring.jacobson R * (cornerRad R e) ^ (k + 1) * Ring.jacobson R := by
  have hJJ : (Ring.jacobson R : Ideal R) * Ring.jacobson R ≤ Ring.jacobson R := Ideal.mul_le_left
  induction k with
  | zero =>
    have h2 : (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R : Ideal R) ^ 2
        = (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) *
          (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) := by
      rw [Submodule.pow_succ, Submodule.pow_one]
    rw [h2, Submodule.pow_one, cornerRad]
    calc (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R : Ideal R) *
          (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R)
        = (Ring.jacobson R * Ideal.span {e}) *
          ((Ring.jacobson R * Ring.jacobson R) * (Ideal.span {e} * Ring.jacobson R)) := by
          simp only [mul_assoc]
      _ ≤ (Ring.jacobson R * Ideal.span {e}) *
          (Ring.jacobson R * (Ideal.span {e} * Ring.jacobson R)) :=
          Ideal.mul_mono le_rfl (Ideal.mul_mono hJJ le_rfl)
      _ = Ring.jacobson R * (Ideal.span {e} * Ring.jacobson R * Ideal.span {e}) *
          Ring.jacobson R := by simp only [mul_assoc]
  | succ k ih =>
    have hsucc : (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R : Ideal R) ^ (k + 3)
        = (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) ^ (k + 2) *
          (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) := Submodule.pow_succ _
    rw [hsucc]
    calc (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R : Ideal R) ^ (k + 2) *
          (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R)
        ≤ (Ring.jacobson R * (cornerRad R e) ^ (k + 1) * Ring.jacobson R) *
          (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) := Ideal.mul_mono ih le_rfl
      _ = (Ring.jacobson R * (cornerRad R e) ^ (k + 1)) *
          ((Ring.jacobson R * Ring.jacobson R) * (Ideal.span {e} * Ring.jacobson R)) := by
          simp only [mul_assoc]
      _ ≤ (Ring.jacobson R * (cornerRad R e) ^ (k + 1)) *
          (Ring.jacobson R * (Ideal.span {e} * Ring.jacobson R)) :=
          Ideal.mul_mono le_rfl (Ideal.mul_mono hJJ le_rfl)
      _ = Ring.jacobson R * ((cornerRad R e) ^ (k + 1) *
          (Ring.jacobson R * (Ideal.span {e} * Ring.jacobson R))) := by simp only [mul_assoc]
      _ = Ring.jacobson R * (((cornerRad R e) ^ (k + 1) * Ideal.span {e}) *
          (Ring.jacobson R * (Ideal.span {e} * Ring.jacobson R))) := by
          rw [cornerRad_pow_mul_span he k]
      _ = Ring.jacobson R * ((cornerRad R e) ^ (k + 1) *
          (Ideal.span {e} * Ring.jacobson R * Ideal.span {e})) * Ring.jacobson R := by
          simp only [mul_assoc]
      _ = Ring.jacobson R * (cornerRad R e) ^ (k + 2) * Ring.jacobson R := by
          rw [← cornerRad_def, ← Submodule.pow_succ]

/-- If the corner radical ideal is nilpotent then so is `J · R e · J`. -/
theorem exists_jacobson_span_pow_eq_bot {e : R} (he : IsIdempotentElem e) {m : ℕ}
    (hm : (cornerRad R e) ^ m = ⊥) :
    ∃ n : ℕ, (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) ^ n = ⊥ := by
  refine ⟨m + 2, le_antisymm ?_ bot_le⟩
  refine (jacobson_span_pow_le he m).trans ?_
  have : (cornerRad R e) ^ (m + 1) ≤ (cornerRad R e) ^ m * cornerRad R e := by
    rw [Submodule.pow_succ]
  refine le_trans (Ideal.mul_mono (Ideal.mul_mono le_rfl this) le_rfl) ?_
  rw [hm]
  simp

/-- The join of two nilpotent ideals, the first two-sided, is nilpotent. -/
theorem exists_sup_pow_eq_bot {A B : Ideal R} [A.IsTwoSided] {p q : ℕ}
    (hA : A ^ p = ⊥) (hB : B ^ q = ⊥) : ∃ n : ℕ, (A ⊔ B) ^ n = ⊥ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, le_antisymm ?_ bot_le⟩
    have htop : (⊤ : Ideal R) = ⊥ := by
      rw [← Ideal.one_eq_top, ← Submodule.pow_zero (M := B)]
      exact hB
    rw [Submodule.pow_one]
    exact le_top.trans (le_of_eq htop)
  · have hq0 : q ≠ 0 := hq.ne'
    have h1 : (A ⊔ B) ^ q ≤ A := by
      refine (Ideal.sup_pow_le_sup_pow_right A B q).trans ?_
      rw [hB]
      simp
    have h2 : ∀ p : ℕ, (A ⊔ B) ^ (q * p) ≤ A ^ p := by
      intro p
      induction p with
      | zero => simp [Submodule.pow_zero]
      | succ p ih =>
        have hmul : q * (p + 1) = q * p + q := by ring
        rw [hmul, Submodule.pow_add _ hq0, Submodule.pow_succ]
        exact Ideal.mul_mono ih h1
    exact ⟨q * p, le_antisymm ((h2 p).trans (le_of_eq hA)) bot_le⟩

/-- `J · R e · J` summed over a list of idempotents. -/
def bigCornerSum (R : Type u) [Ring R] : List R → Ideal R
  | [] => ⊥
  | e :: t => (Ring.jacobson R * Ideal.span {e} * Ring.jacobson R) ⊔ bigCornerSum R t

theorem exists_bigCornerSum_pow_eq_bot {l : List R}
    (hidem : ∀ e ∈ l, IsIdempotentElem e)
    (h : ∀ e ∈ l, ∃ m : ℕ, (cornerRad R e) ^ m = ⊥) :
    ∃ n : ℕ, (bigCornerSum R l) ^ n = ⊥ := by
  induction l with
  | nil => exact ⟨1, by rw [Submodule.pow_one]; rfl⟩
  | cons e t ih =>
    obtain ⟨m, hm⟩ := h e (by simp)
    obtain ⟨p, hp⟩ := exists_jacobson_span_pow_eq_bot (hidem e (by simp)) hm
    obtain ⟨n, hn⟩ := ih (fun a ha => hidem a (by simp [ha])) (fun a ha => h a (by simp [ha]))
    exact exists_sup_pow_eq_bot hp hn

theorem mul_sum_mul_mem_bigCornerSum {a b : R} (ha : a ∈ Ring.jacobson R)
    (hb : b ∈ Ring.jacobson R) (l : List R) : a * l.sum * b ∈ bigCornerSum R l := by
  induction l with
  | nil => simp [bigCornerSum]
  | cons e t ih =>
    have hsplit : a * (e :: t).sum * b = a * e * b + a * t.sum * b := by
      rw [List.sum_cons]; noncomm_ring
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_sup_left
        (Ideal.mul_mem_mul (Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self e)) hb)
    · exact Submodule.mem_sup_right ih

theorem jacobson_sq_le_bigCornerSum {l : List R} (hsum : l.sum = 1) :
    Ring.jacobson R * Ring.jacobson R ≤ bigCornerSum R l := by
  rw [Ideal.mul_le]
  intro a ha b hb
  have := mul_sum_mul_mem_bigCornerSum ha hb l
  rwa [hsum, mul_one] at this

theorem jacobson_pow_le_sq_pow (n : ℕ) :
    (Ring.jacobson R) ^ (2 * n) ≤ (Ring.jacobson R * Ring.jacobson R) ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
    have hsq : (Ring.jacobson R : Ideal R) ^ 2 = Ring.jacobson R * Ring.jacobson R := by
      rw [Submodule.pow_succ, Submodule.pow_one]
    rw [h2, Ideal.IsTwoSided.pow_add, hsq, Submodule.pow_succ]
    exact Ideal.mul_mono ih le_rfl

/-- **From nilpotent corner radicals to a nilpotent Jacobson radical.** If `1` is a finite sum of
idempotents whose corner radicals `e J e` generate nilpotent ideals, then `J(R)` is nilpotent:
`J² = ⨆ᵢ J eᵢ J`, each `J eᵢ J` is a nilpotent two-sided ideal, and a finite join of nilpotent
two-sided ideals is nilpotent. -/
theorem isNilpotent_jacobson_of_cornerRad {l : List R} (hsum : l.sum = 1)
    (hidem : ∀ e ∈ l, IsIdempotentElem e)
    (h : ∀ e ∈ l, ∃ m : ℕ, (cornerRad R e) ^ m = ⊥) : IsNilpotent (Ring.jacobson R) := by
  obtain ⟨n, hn⟩ := exists_bigCornerSum_pow_eq_bot hidem h
  refine ⟨2 * n, ?_⟩
  rw [Submodule.zero_eq_bot, le_antisymm_iff]
  refine ⟨?_, bot_le⟩
  refine (jacobson_pow_le_sq_pow n).trans ?_
  refine le_trans (Ideal.pow_right_mono (jacobson_sq_le_bigCornerSum hsum) n) ?_
  rw [hn]

end IdealArithmetic

section LocalIdempotentFamily

variable {R : Type u} [Ring R]

/-- **A ring with semisimple Jacobson quotient and nil radical has a complete orthogonal family of
local idempotents.**

The family is produced in `R ⧸ J(R)` (`exists_completeOrthogonalIdempotents_isSimpleModule`, whose
pieces `S ε` are simple, so each corner `ε S ε` is a division ring by Brauer's lemma
`exists_corner_inverse`) and lifted along the nil ideal `J(R)`
(`CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`); locality of the lift is the standard
"invertible modulo a nil ideal ⟹ invertible in the corner" step
(`exists_corner_inv_sub_of_mem_jacobson`). -/
theorem exists_local_idempotents (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ y ∈ Ring.jacobson R, IsNilpotent y) :
    ∃ (n : ℕ) (e : Fin n → R), (∑ i, e i = 1) ∧ ∀ i, IsLocalIdempotent (e i) := by
  classical
  have := hss
  obtain ⟨n, ε, hcomplete, hsimple⟩ :=
    exists_completeOrthogonalIdempotents_isSimpleModule (R ⧸ Ring.jacobson R)
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x :=
    fun x hx => hnil x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨e, he, hmap⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker (Ideal.Quotient.mk (Ring.jacobson R))
      hker hcomplete (fun i => RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective (ε i)))
  refine ⟨n, e, he.complete, fun i => ?_⟩
  have hei : Ideal.Quotient.mk (Ring.jacobson R) (e i) = ε i := congrFun hmap i
  have hidem : IsIdempotentElem (e i) := he.idem i
  have hεidem : IsIdempotentElem (ε i) := hcomplete.idem i
  have hatom : IsAtom (Ideal.span ({ε i} : Set (R ⧸ Ring.jacobson R))) :=
    isSimpleModule_iff_isAtom.mp (hsimple i)
  have hne : e i ≠ 0 := by
    intro h0
    refine hatom.ne_bot ?_
    rw [← hei, h0, map_zero]
    simp
  refine isLocalIdempotent_of_leftInv_dichotomy hidem hne ?_
  intro a hea hae
  by_cases haJ : a ∈ Ring.jacobson R
  · obtain ⟨b, hb1, hb2, _, hb4⟩ := exists_corner_inv_sub_of_mem_jacobson hidem hea hae haJ
    exact Or.inr ⟨b, hb1, hb2, hb4⟩
  · refine Or.inl ?_
    have hma : Ideal.Quotient.mk (Ring.jacobson R) a ≠ 0 := fun h =>
      haJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have haa : e i * a * e i = a := by rw [hea, hae]
    have hcorner : ε i * Ideal.Quotient.mk (Ring.jacobson R) a * ε i =
        Ideal.Quotient.mk (Ring.jacobson R) a := by
      rw [← hei, ← map_mul, ← map_mul, haa]
    have hne' : ε i * Ideal.Quotient.mk (Ring.jacobson R) a * ε i ≠ 0 := by
      rw [hcorner]; exact hma
    obtain ⟨B, hB, -⟩ := exists_corner_inverse hεidem hatom hne'
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective B
    set c : R := e i * b * e i with hc
    have hmc : Ideal.Quotient.mk (Ring.jacobson R) c = ε i * B * ε i := by
      rw [hc, map_mul, map_mul, hei, hb]
    have hca : Ideal.Quotient.mk (Ring.jacobson R) (c * a) = ε i := by
      rw [map_mul, hmc, ← hcorner, hB]
    set j : R := e i - c * a with hj
    have hjJ : j ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hj, map_sub, hca, hei, sub_self]
    have hcc : e i * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hidem.eq]
    have hce : c * e i = c := by rw [hc, mul_assoc, hidem.eq]
    have hej : e i * j = j := by
      rw [hj, mul_sub, hidem.eq, ← mul_assoc, hcc]
    have hje : j * e i = j := by
      rw [hj, sub_mul, hidem.eq, mul_assoc, hae]
    obtain ⟨d, hd1, hd2, -, hd4⟩ := exists_corner_inv_sub_of_mem_jacobson hidem hej hje hjJ
    refine ⟨d * c, ?_, ?_, ?_⟩
    · rw [← mul_assoc, hd1]
    · rw [mul_assoc, hce]
    · have hsub : e i - j = c * a := by rw [hj]; abel
      rw [mul_assoc, ← hsub]
      exact hd4

/-- **A left distributive ring with semisimple Jacobson quotient and T-nilpotent radical (on
either side) is semiprimary.**

This is the full content of DART `LOG_000226`, for *all four* combinations of sides, and does not
go through finite generation of `J` (which would need the T-nilpotence and the distributivity to
be on the same side).

Proof: `1 = ∑ eᵢ` with `eᵢ` local (`exists_local_idempotents`); each corner `eᵢ R eᵢ` is a chain
ring because the lattice of left ideals of `R` is distributive, so its radical `eᵢ J eᵢ` is
principal and, being T-nilpotent, nilpotent (`exists_cornerRad_pow_eq_bot`); hence each two-sided
ideal `J eᵢ J` is nilpotent, and `J² = ⨆ᵢ J eᵢ J` is a finite join of nilpotent two-sided ideals
(`isNilpotent_jacobson_of_cornerRad`). -/
theorem isNilpotent_jacobson_of_distrib {R : Type u} [Ring R]
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hT : IsLeftTNilpotent (Ring.jacobson R) ∨ IsRightTNilpotent (Ring.jacobson R)) :
    IsNilpotent (Ring.jacobson R) := by
  have hnil : ∀ y ∈ Ring.jacobson R, IsNilpotent y := by
    rcases hT with h | h
    · exact fun y hy => h.isNilpotent hy
    · exact fun y hy => h.isNilpotent hy
  obtain ⟨n, e, hsum, hloc⟩ := exists_local_idempotents hss hnil
  refine isNilpotent_jacobson_of_cornerRad (l := List.ofFn e) ?_ ?_ ?_
  · rw [List.sum_ofFn]; exact hsum
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (hloc i).isIdempotentElem
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact exists_cornerRad_pow_eq_bot hd (hloc i) hT

end LocalIdempotentFamily

end DartLean
