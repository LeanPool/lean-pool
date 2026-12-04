/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.AraExchange


/-!
# Ara's Lemma 1 and Theorem 2

P. Ara, *Strongly π-regular rings have stable range one*, Proc. AMS **124** (1996), 3293–3298.

**Theorem 2.** *Every nilpotent regular element of an exchange ring is unit-regular.*

Ara proves it with **Lemma 1**, an infinite ladder of right-ideal decompositions built by
repeated use of the exchange property.  This file carries out that ladder for **left** ideals of
a strongly π-regular ring, relative to a corner `f R f` (which is what `T123` needs), using the
elementwise exchange refinement of `DartLean.Slop.Regular.AraExchange` in place of the
    module-theoretic
exchange property.

## The dictionary

Ara works with right ideals and right annihilators; mirrored to the left,
for `a ∈ fRf` regular with inner inverse `b` (`a b a = a`, `b a b = b`):

| Ara                    | here                                                          |
| ---------------------- | ------------------------------------------------------------- |
| `R`                    | `F = R ∙ f`                                                   |
| `K = rann a`           | `K = R ∙ κ`, `κ = f - a b`  (`{x ∈ F : x a = 0}`)             |
| `aR`                   | `F ∙ a = R ∙ (b a)`                                            |
| `E` (complement of aR) | `E = R ∙ ε`, `ε = f - b a`                                     |
| `a X`                  | `X ∙ a = X.map (LinearMap.mulRight R a)`                        |
| `a` unit-regular       | `κ ≈ ε` (Murray–von Neumann equivalent idempotents)            |

Ara's `Aᵢ, Bᵢ` are merged into a single `Dᵢ = Aᵢ ⊕ Bᵢ` (and `D'ᵢ = A'ᵢ ⊕ B'ᵢ`), which halves the
bookkeeping and turns his relation (4) plus the middle clause of (5) into the single equation
`Dᵢ₊₁ ⊕ D'ᵢ₊₁ = D'ᵢ ⊕ Dᵢ∙a`.  The telescoping identity that his proof performs afresh at every
stage is carried as an invariant instead, in the form `W = E ⊕ G∙a` where `W = G ⊔ D ⊔ D'` and
`G = D₁ ⊕ ⋯ ⊕ Dᵢ₋₁`; this is the one place where the *history* of the construction matters.
-/

@[expose] public section

namespace DartLean

namespace AraLemma1

open AraExchange

universe u

variable {R : Type u} [Ring R]

/-! ## Right multiplication, and images of left ideals -/

/-- The image `X ∙ a` of a left ideal `X` under right multiplication by `a`. -/
def mulRight (X : Ideal R) (a : R) : Ideal R := Submodule.map (LinearMap.mulRight R a) X

theorem mem_mulRight {X : Ideal R} {a z : R} : z ∈ mulRight X a ↔ ∃ x ∈ X, x * a = z :=
  Submodule.mem_map

theorem mulRight_mono {X Y : Ideal R} (h : X ≤ Y) (a : R) : mulRight X a ≤ mulRight Y a :=
  Submodule.map_mono h

theorem mulRight_span (a e : R) :
    mulRight (Ideal.span {e} : Ideal R) a = Ideal.span {e * a} := by
  refine le_antisymm ?_ ?_
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := mem_mulRight.mp hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨r, by simp [mul_assoc]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact mem_mulRight.mpr ⟨e, Ideal.mem_span_singleton_self e, rfl⟩

theorem mulRight_sup (a : R) (X Y : Ideal R) :
    mulRight (X ⊔ Y) a = mulRight X a ⊔ mulRight Y a := by
  refine le_antisymm ?_ (sup_le (mulRight_mono le_sup_left a) (mulRight_mono le_sup_right a))
  rintro z hz
  obtain ⟨x, hx, rfl⟩ := mem_mulRight.mp hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have hadd : (u + v) * a = u * a + v * a := add_mul u v a
  rw [hadd]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (mem_mulRight.mpr ⟨u, hu, rfl⟩))
    (Submodule.mem_sup_right (mem_mulRight.mpr ⟨v, hv, rfl⟩))

/-- Images of independent left ideals under an injective right multiplication are
independent. -/
theorem mulRight_inf_bot (a : R) {X Y : Ideal R} (hinj : ∀ z ∈ X ⊔ Y, z * a = 0 → z = 0)
    (h : X ⊓ Y = ⊥) : mulRight X a ⊓ mulRight Y a = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨x, hx, hxz⟩ := mem_mulRight.mp hz.1
  obtain ⟨y, hy, hyz⟩ := mem_mulRight.mp hz.2
  have hsub : (y - x) * a = 0 := by rw [sub_mul, hxz, hyz]; abel
  have hmem : y - x ∈ X ⊔ Y :=
    Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left hx)
  have hyx : y = x := sub_eq_zero.mp (hinj _ hmem hsub)
  have hxXY : x ∈ X ⊓ Y := ⟨hx, hyx ▸ hy⟩
  rw [h] at hxXY
  have hx0 : x = 0 := by simpa using hxXY
  have hz0 : z = 0 := by rw [← hxz, hx0, zero_mul]
  simpa using hz0

/-! ## Murray–von Neumann equivalence of idempotents

`IEquiv e e'` says exactly that the left ideals `R ∙ e` and `R ∙ e'` are isomorphic: an
`R`-linear map `R ∙ e → R ∙ e'` is right multiplication by an element of `e R e'`. -/

/-- Murray–von Neumann equivalence of idempotents: `R ∙ e ≅ R ∙ e'` as left `R`-modules. -/
def IEquiv (e e' : R) : Prop :=
  e * e = e ∧ e' * e' = e' ∧
    ∃ x y : R, x * y = e ∧ y * x = e' ∧ e * x * e' = x ∧ e' * y * e = y

theorem norm_right {e e' x : R} (he' : e' * e' = e') (h : e * x * e' = x) : x * e' = x := by
  conv_lhs => rw [← h]
  calc e * x * e' * e' = e * x * (e' * e') := by simp only [mul_assoc]
    _ = x := by rw [he', h]

theorem norm_left {e e' x : R} (he : e * e = e) (h : e * x * e' = x) : e * x = x := by
  conv_lhs => rw [← h]
  calc e * (e * x * e') = (e * e) * x * e' := by simp only [mul_assoc]
    _ = x := by rw [he, h]

theorem IEquiv.left_idem {e e' : R} (h : IEquiv e e') : e * e = e := h.1

theorem IEquiv.right_idem {e e' : R} (h : IEquiv e e') : e' * e' = e' := h.2.1

theorem IEquiv.refl {e : R} (he : e * e = e) : IEquiv e e :=
  ⟨he, he, e, e, he, he, by rw [he, he], by rw [he, he]⟩

theorem IEquiv.symm {e e' : R} (h : IEquiv e e') : IEquiv e' e := by
  obtain ⟨he, he', x, y, h1, h2, h3, h4⟩ := h
  exact ⟨he', he, y, x, h2, h1, h4, h3⟩

theorem IEquiv.trans {e e' e'' : R} (h : IEquiv e e') (h' : IEquiv e' e'') : IEquiv e e'' := by
  obtain ⟨he, he', x, y, h1, h2, h3, h4⟩ := h
  obtain ⟨_, he'', u, v, h1', h2', h3', h4'⟩ := h'
  have hex : e * x = x := norm_left he h3
  have hxe' : x * e' = x := norm_right he' h3
  have he'u : e' * u = u := norm_left he' h3'
  have hue'' : u * e'' = u := norm_right he'' h3'
  have he''v : e'' * v = v := norm_left he'' h4'
  have hye : y * e = y := norm_right he h4
  refine ⟨he, he'', x * u, v * y, ?_, ?_, ?_, ?_⟩
  · calc x * u * (v * y) = x * (u * v) * y := by simp only [mul_assoc]
      _ = x * e' * y := by rw [h1']
      _ = e := by rw [hxe', h1]
  · calc v * y * (x * u) = v * (y * x) * u := by simp only [mul_assoc]
      _ = v * (e' * u) := by rw [h2]; simp only [mul_assoc]
      _ = e'' := by rw [he'u, h2']
  · calc e * (x * u) * e'' = (e * x) * (u * e'') := by simp only [mul_assoc]
      _ = x * u := by rw [hex, hue'']
  · calc e'' * (v * y) * e = (e'' * v) * (y * e) := by simp only [mul_assoc]
      _ = v * y := by rw [he''v, hye]

/-- Idempotents generating the same left ideal are equivalent. -/
theorem IEquiv.of_span_eq {e e' : R} (he : e * e = e) (he' : e' * e' = e')
    (h : (Ideal.span {e} : Ideal R) = Ideal.span {e'}) : IEquiv e e' := by
  have h1 : e * e' = e := (mem_span_idem he').mp (h ▸ Ideal.mem_span_singleton_self e)
  have h2 : e' * e = e' :=
    (mem_span_idem he).mp (h ▸ Ideal.mem_span_singleton_self e' : e' ∈ Ideal.span {e})
  exact ⟨he, he', e, e', h1, h2, by rw [he, h1], by rw [he', h2]⟩

/-- Additivity over orthogonal pairs. -/
theorem IEquiv.add {e₁ e₂ e₁' e₂' : R} (h₁ : IEquiv e₁ e₁') (h₂ : IEquiv e₂ e₂')
    (ho : e₁ * e₂ = 0) (ho' : e₂ * e₁ = 0) (hp : e₁' * e₂' = 0) (hp' : e₂' * e₁' = 0) :
    IEquiv (e₁ + e₂) (e₁' + e₂') := by
  obtain ⟨he₁, he₁', x₁, y₁, ha₁, hb₁, hc₁, hd₁⟩ := h₁
  obtain ⟨he₂, he₂', x₂, y₂, ha₂, hb₂, hc₂, hd₂⟩ := h₂
  have hx₁e₁' : x₁ * e₁' = x₁ := norm_right he₁' hc₁
  have he₁x₁ : e₁ * x₁ = x₁ := norm_left he₁ hc₁
  have hx₂e₂' : x₂ * e₂' = x₂ := norm_right he₂' hc₂
  have he₂x₂ : e₂ * x₂ = x₂ := norm_left he₂ hc₂
  have hy₁e₁ : y₁ * e₁ = y₁ := norm_right he₁ hd₁
  have he₁'y₁ : e₁' * y₁ = y₁ := norm_left he₁' hd₁
  have hy₂e₂ : y₂ * e₂ = y₂ := norm_right he₂ hd₂
  have he₂'y₂ : e₂' * y₂ = y₂ := norm_left he₂' hd₂
  -- the eight vanishing products
  have hx₁e₂' : x₁ * e₂' = 0 := by
    conv_lhs => rw [← hx₁e₁']
    rw [mul_assoc, hp, mul_zero]
  have hx₂e₁' : x₂ * e₁' = 0 := by
    conv_lhs => rw [← hx₂e₂']
    rw [mul_assoc, hp', mul_zero]
  have he₁x₂ : e₁ * x₂ = 0 := by
    conv_lhs => rw [← he₂x₂]
    rw [← mul_assoc, ho, zero_mul]
  have he₂x₁ : e₂ * x₁ = 0 := by
    conv_lhs => rw [← he₁x₁]
    rw [← mul_assoc, ho', zero_mul]
  have hy₁e₂ : y₁ * e₂ = 0 := by
    conv_lhs => rw [← hy₁e₁]
    rw [mul_assoc, ho, mul_zero]
  have hy₂e₁ : y₂ * e₁ = 0 := by
    conv_lhs => rw [← hy₂e₂]
    rw [mul_assoc, ho', mul_zero]
  have he₁'y₂ : e₁' * y₂ = 0 := by
    conv_lhs => rw [← he₂'y₂]
    rw [← mul_assoc, hp, zero_mul]
  have he₂'y₁ : e₂' * y₁ = 0 := by
    conv_lhs => rw [← he₁'y₁]
    rw [← mul_assoc, hp', zero_mul]
  have hx₁y₂ : x₁ * y₂ = 0 := by
    conv_lhs => rw [← hx₁e₁']
    rw [mul_assoc, he₁'y₂, mul_zero]
  have hx₂y₁ : x₂ * y₁ = 0 := by
    conv_lhs => rw [← hx₂e₂']
    rw [mul_assoc, he₂'y₁, mul_zero]
  have hy₁x₂ : y₁ * x₂ = 0 := by
    conv_lhs => rw [← hy₁e₁]
    rw [mul_assoc, he₁x₂, mul_zero]
  have hy₂x₁ : y₂ * x₁ = 0 := by
    conv_lhs => rw [← hy₂e₂]
    rw [mul_assoc, he₂x₁, mul_zero]
  have z₁ : e₁ * x₁ * e₂' = 0 := by rw [mul_assoc, hx₁e₂', mul_zero]
  have z₂ : e₂ * x₂ * e₁' = 0 := by rw [mul_assoc, hx₂e₁', mul_zero]
  have z₃ : e₁ * x₂ * e₁' = 0 := by rw [he₁x₂, zero_mul]
  have z₄ : e₁ * x₂ * e₂' = 0 := by rw [he₁x₂, zero_mul]
  have z₅ : e₂ * x₁ * e₁' = 0 := by rw [he₂x₁, zero_mul]
  have z₆ : e₂ * x₁ * e₂' = 0 := by rw [he₂x₁, zero_mul]
  have w₁ : e₁' * y₁ * e₂ = 0 := by rw [mul_assoc, hy₁e₂, mul_zero]
  have w₂ : e₂' * y₂ * e₁ = 0 := by rw [mul_assoc, hy₂e₁, mul_zero]
  have w₃ : e₁' * y₂ * e₁ = 0 := by rw [he₁'y₂, zero_mul]
  have w₄ : e₁' * y₂ * e₂ = 0 := by rw [he₁'y₂, zero_mul]
  have w₅ : e₂' * y₁ * e₁ = 0 := by rw [he₂'y₁, zero_mul]
  have w₆ : e₂' * y₁ * e₂ = 0 := by rw [he₂'y₁, zero_mul]
  refine ⟨add_idem_of_ortho he₁ he₂ ho ho', add_idem_of_ortho he₁' he₂' hp hp',
    x₁ + x₂, y₁ + y₂, ?_, ?_, ?_, ?_⟩
  · calc (x₁ + x₂) * (y₁ + y₂) = x₁ * y₁ + x₁ * y₂ + (x₂ * y₁ + x₂ * y₂) := by noncomm_ring
      _ = e₁ + e₂ := by rw [ha₁, ha₂, hx₁y₂, hx₂y₁]; abel
  · calc (y₁ + y₂) * (x₁ + x₂) = y₁ * x₁ + y₁ * x₂ + (y₂ * x₁ + y₂ * x₂) := by noncomm_ring
      _ = e₁' + e₂' := by rw [hb₁, hb₂, hy₁x₂, hy₂x₁]; abel
  · calc (e₁ + e₂) * (x₁ + x₂) * (e₁' + e₂')
        = e₁ * x₁ * e₁' + e₁ * x₁ * e₂' + (e₁ * x₂ * e₁' + e₁ * x₂ * e₂')
          + (e₂ * x₁ * e₁' + e₂ * x₁ * e₂' + (e₂ * x₂ * e₁' + e₂ * x₂ * e₂')) := by
          noncomm_ring
      _ = x₁ + x₂ := by rw [hc₁, hc₂, z₁, z₂, z₃, z₄, z₅, z₆]; abel
  · calc (e₁' + e₂') * (y₁ + y₂) * (e₁ + e₂)
        = e₁' * y₁ * e₁ + e₁' * y₁ * e₂ + (e₁' * y₂ * e₁ + e₁' * y₂ * e₂)
          + (e₂' * y₁ * e₁ + e₂' * y₁ * e₂ + (e₂' * y₂ * e₁ + e₂' * y₂ * e₂)) := by
          noncomm_ring
      _ = y₁ + y₂ := by rw [hd₁, hd₂, w₁, w₂, w₃, w₄, w₅, w₆]; abel

/-- **Complements of a common summand are equivalent** (relative to an idempotent `f`):
if `p + q = f = p' + q'` are two splittings into orthogonal idempotents of `f R f` and
`R ∙ p = R ∙ p'`, then `q` and `q'` are equivalent. -/
theorem IEquiv.of_common_complement {f p q p' q' : R} (hf : f * f = f)
    (hq : q * q = q) (hp' : p' * p' = p') (hq' : q' * q' = q')
    (hsum : p + q = f) (hsum' : p' + q' = f)
    (hpf : p * f = p) (hfp' : f * p' = p') (hp'f : p' * f = p') (hfp : f * p = p)
    (hp : p * p = p)
    (hspan : (Ideal.span {p} : Ideal R) = Ideal.span {p'}) : IEquiv q q' := by
  have hpp' : p * p' = p := (mem_span_idem hp').mp (hspan ▸ Ideal.mem_span_singleton_self p)
  have hp'p : p' * p = p' :=
    (mem_span_idem hp).mp (hspan ▸ Ideal.mem_span_singleton_self p' : p' ∈ Ideal.span {p})
  have hqval : q = f - p := by rw [← hsum]; abel
  have hq'val : q' = f - p' := by rw [← hsum']; abel
  have h1 : q * q' = q' := by
    rw [hqval, hq'val]
    have h : (f - p) * (f - p') = f * f - p * f - (f * p' - p * p') := by noncomm_ring
    rw [h, hf, hpf, hfp', hpp']; abel
  have h2 : q' * q = q := by
    rw [hqval, hq'val]
    have h : (f - p') * (f - p) = f * f - p' * f - (f * p - p' * p) := by noncomm_ring
    rw [h, hf, hp'f, hfp, hp'p]; abel
  exact ⟨hq, hq', q', q, h2, h1, by rw [h1, hq'], by rw [h2, hq]⟩

/-! ## Isomorphism of summands, as a relation on left ideals -/

/-- `SEquiv X Y`: the left ideals `X` and `Y` are generated by equivalent idempotents, i.e.
they are isomorphic as left `R`-modules (and are direct summands). -/
def SEquiv (X Y : Ideal R) : Prop :=
  ∃ x y : R, IEquiv x y ∧ X = Ideal.span {x} ∧ Y = Ideal.span {y}

theorem SEquiv.of_ieq {x y : R} (h : IEquiv x y) :
    SEquiv (Ideal.span {x} : Ideal R) (Ideal.span {y}) := ⟨x, y, h, rfl, rfl⟩

theorem SEquiv.refl {x : R} (hx : x * x = x) :
    SEquiv (Ideal.span {x} : Ideal R) (Ideal.span {x}) := ⟨x, x, IEquiv.refl hx, rfl, rfl⟩

theorem SEquiv.symm {X Y : Ideal R} (h : SEquiv X Y) : SEquiv Y X := by
  obtain ⟨x, y, h, hX, hY⟩ := h
  exact ⟨y, x, h.symm, hY, hX⟩

theorem SEquiv.trans {X Y Z : Ideal R} (h : SEquiv X Y) (h' : SEquiv Y Z) : SEquiv X Z := by
  obtain ⟨x, y, hxy, hX, hY⟩ := h
  obtain ⟨y', z, hyz, hY', hZ⟩ := h'
  have hspan : (Ideal.span {y} : Ideal R) = Ideal.span {y'} := hY ▸ hY'
  exact ⟨x, z, hxy.trans ((IEquiv.of_span_eq hxy.right_idem hyz.left_idem hspan).trans hyz),
    hX, hZ⟩

/-- Additivity: independent summands add. -/
theorem SEquiv.add {u v : R} (hu : u * u = u) (hv : v * v = v) {X₁ X₂ Y₁ Y₂ : Ideal R}
    (hX : X₁ ⊓ X₂ = ⊥) (hXs : X₁ ⊔ X₂ = Ideal.span {u})
    (hY : Y₁ ⊓ Y₂ = ⊥) (hYs : Y₁ ⊔ Y₂ = Ideal.span {v})
    (h₁ : SEquiv X₁ Y₁) (h₂ : SEquiv X₂ Y₂) : SEquiv (X₁ ⊔ X₂) (Y₁ ⊔ Y₂) := by
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂, hx₂₁, hxsum, _, _, hX₁, hX₂⟩ := exists_ortho_of_dec hu hX hXs
  obtain ⟨y₁, y₂, hy₁, hy₂, hy₁₂, hy₂₁, hysum, _, _, hY₁, hY₂⟩ := exists_ortho_of_dec hv hY hYs
  obtain ⟨a₁, b₁, hab₁, hA₁, hB₁⟩ := h₁
  obtain ⟨a₂, b₂, hab₂, hA₂, hB₂⟩ := h₂
  have e₁ : IEquiv x₁ y₁ :=
    ((IEquiv.of_span_eq hx₁ hab₁.left_idem (hX₁ ▸ hA₁)).trans hab₁).trans
      (IEquiv.of_span_eq hab₁.right_idem hy₁ (hB₁ ▸ hY₁ : (Ideal.span {b₁} : Ideal R) = _))
  have e₂ : IEquiv x₂ y₂ :=
    ((IEquiv.of_span_eq hx₂ hab₂.left_idem (hX₂ ▸ hA₂)).trans hab₂).trans
      (IEquiv.of_span_eq hab₂.right_idem hy₂ (hB₂ ▸ hY₂ : (Ideal.span {b₂} : Ideal R) = _))
  refine ⟨x₁ + x₂, y₁ + y₂, e₁.add e₂ hx₁₂ hx₂₁ hy₁₂ hy₂₁, ?_, ?_⟩
  · rw [hX₁, hX₂, sup_span_of_ortho hx₁ hx₂ hx₁₂ hx₂₁]
  · rw [hY₁, hY₂, sup_span_of_ortho hy₁ hy₂ hy₁₂ hy₂₁]

/-- **Right multiplication by `a` is an isomorphism on a summand disjoint from `lann a`.** -/
theorem sEquiv_mulRight {a d d₂ : R} (hd : d * d = d) (hd₂ : d₂ * d₂ = d₂)
    (hinj : ∀ z ∈ (Ideal.span {d} : Ideal R), z * a = 0 → z = 0)
    (heq : mulRight (Ideal.span {d} : Ideal R) a = Ideal.span {d₂}) :
    SEquiv (Ideal.span {d} : Ideal R) (Ideal.span {d₂}) := by
  have hmem : d₂ ∈ mulRight (Ideal.span {d} : Ideal R) a := heq ▸ Ideal.mem_span_singleton_self d₂
  obtain ⟨c, hc, hca⟩ := mem_mulRight.mp hmem
  have hcd : c * d = c := (mem_span_idem hd).mp hc
  have hdad₂ : (d * a) * d₂ = d * a := by
    refine (mem_span_idem hd₂).mp ?_
    rw [← heq]
    exact mem_mulRight.mpr ⟨d, Ideal.mem_span_singleton_self d, rfl⟩
  have hdac : d * a * c = d := by
    have hmem' : d * a * c - d ∈ (Ideal.span {d} : Ideal R) := by
      refine (mem_span_idem hd).mpr ?_
      have h1 : (d * a * c) * d = d * a * c := by
        calc (d * a * c) * d = d * a * (c * d) := by simp only [mul_assoc]
          _ = d * a * c := by rw [hcd]
      rw [sub_mul, h1, hd]
    refine sub_eq_zero.mp (hinj _ hmem' ?_)
    have h2 : (d * a * c - d) * a = (d * a) * (c * a) - d * a := by simp only [mul_assoc, sub_mul]
    rw [h2, hca, hdad₂, sub_self]
  refine ⟨d, d₂, ⟨hd, hd₂, d * a, d₂ * c, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · calc (d * a) * (d₂ * c) = ((d * a) * d₂) * c := by simp only [mul_assoc]
      _ = d * a * c := by rw [hdad₂]
      _ = d := hdac
  · calc (d₂ * c) * (d * a) = d₂ * (c * d) * a := by simp only [mul_assoc]
      _ = d₂ * (c * a) := by rw [hcd]; simp only [mul_assoc]
      _ = d₂ := by rw [hca, hd₂]
  · calc d * (d * a) * d₂ = (d * d) * (a * d₂) := by simp only [mul_assoc]
      _ = (d * a) * d₂ := by rw [hd]; simp only [mul_assoc]
      _ = d * a := hdad₂
  · calc d₂ * (d₂ * c) * d = (d₂ * d₂) * (c * d) := by simp only [mul_assoc]
      _ = d₂ * c := by rw [hd₂, hcd]

/-! ## The ladder

Throughout, `f` is an idempotent, `a b ∈ f R f` with `a b a = a` and `b a b = b`, so that inside
`F = R ∙ f`:

* `K = R ∙ (f - a b) = {x ∈ F : x a = 0}` is the (left) annihilator of `a`;
* `F ∙ a = R ∙ (b a)`, with complement `E = R ∙ (f - b a)`.
-/

section Ladder

variable {f a b : R}

/-- `K = R ∙ (f - a b)` is exactly `{x ∈ F : x a = 0}`. -/
theorem mem_kernel_iff (haba : a * b * a = a) (hfa : f * a = a) {z : R}
    (hzf : z * f = z) : z * a = 0 ↔ z * (f - a * b) = z := by
  constructor
  · intro h
    have : z * (f - a * b) = z * f - (z * a) * b := by simp only [mul_sub, mul_assoc]
    rw [this, h, hzf, zero_mul, sub_zero]
  · intro h
    have h2 : z * a = (z * (f - a * b)) * a := by rw [h]
    rw [h2]
    have h3 : (z * (f - a * b)) * a = z * (f * a) - z * (a * b * a) := by
      simp only [sub_mul, mul_assoc, mul_sub]
    rw [h3, haba, hfa, sub_self]

/-- The state of Ara's ladder at stage `n ≥ 1`, relative to the corner `R ∙ f`.

`K ⊕ G ⊕ D ⊕ C = F` is Ara's (1) (with `H = G ⊕ D` his `⊕_{j≤i} (Aⱼ ⊕ Bⱼ)` and `G` its first
`i-1` terms); `hEsup`/`hEinf` are the telescoped form of his second decomposition;
`hJ4` is his (2); `hJ5` is the containment `Cᵢ ⊆ aⁱR` that makes the ladder terminate. -/
structure Stage (f a b : R) (n : ℕ) where
  /-- The idempotent generating the kernel summand. -/
  k : R
  /-- The idempotent generating the accumulated summand. -/
  g : R
  /-- The idempotent generating the new summand of the current rung. -/
  d : R
  /-- The idempotent generating the remainder passed to the next rung. -/
  c : R
  /-- The complementary ideal paired with the new summand. -/
  D' : Ideal R
  /-- The idempotent generating the sum of the new summand and its complement. -/
  v : R
  hk : k * k = k
  hg : g * g = g
  hd : d * d = d
  hc : c * c = c
  hkg : k * g = 0
  hgk : g * k = 0
  hkd : k * d = 0
  hdk : d * k = 0
  hkc : k * c = 0
  hck : c * k = 0
  hgd : g * d = 0
  hdg : d * g = 0
  hgc : g * c = 0
  hcg : c * g = 0
  hdc : d * c = 0
  hcd : c * d = 0
  hsum : k + g + d + c = f
  hkspan : (Ideal.span {k} : Ideal R) = Ideal.span {f - a * b}
  hEinf : (Ideal.span {f - b * a} : Ideal R) ⊓ mulRight (Ideal.span {g}) a = ⊥
  hEsup : (Ideal.span {f - b * a} : Ideal R) ⊔ mulRight (Ideal.span {g}) a
            = Ideal.span {g} ⊔ Ideal.span {d} ⊔ D'
  hHD' : (Ideal.span {g + d} : Ideal R) ⊓ D' = ⊥
  hv : v * v = v
  hDD'inf : (Ideal.span {d} : Ideal R) ⊓ D' = ⊥
  hDD'sup : (Ideal.span {d} : Ideal R) ⊔ D' = Ideal.span {v}
  hJ4 : SEquiv (Ideal.span {f - b * a} : Ideal R) (Ideal.span {d} ⊔ D')
  hJ5 : ∃ z : R, c = z * a ^ n

/-- Basic identities for a regular element of a corner. -/
theorem corner_facts (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbf : b * f = b) (haba : a * b * a = a) (hbab : b * a * b = b) :
    (a * b) * (a * b) = a * b ∧ (b * a) * (b * a) = b * a ∧
      (f - a * b) * (f - a * b) = f - a * b ∧ (f - b * a) * (f - b * a) = f - b * a ∧
      (f - b * a) * (b * a) = 0 ∧ (b * a) * (f - b * a) = 0 ∧
      (f - a * b) * (a * b) = 0 ∧ (a * b) * (f - a * b) = 0 := by
  have hab : (a * b) * (a * b) = a * b := by
    calc (a * b) * (a * b) = (a * b * a) * b := by simp only [mul_assoc]
      _ = a * b := by rw [haba]
  have hba : (b * a) * (b * a) = b * a := by
    calc (b * a) * (b * a) = (b * a * b) * a := by simp only [mul_assoc]
      _ = b * a := by rw [hbab]
  have hfab : f * (a * b) = a * b := by rw [← mul_assoc, hfa]
  have habf : (a * b) * f = a * b := by rw [mul_assoc, hbf]
  have hfba : f * (b * a) = b * a := by rw [← mul_assoc, hfb]
  have hbaf : (b * a) * f = b * a := by rw [mul_assoc, haf]
  refine ⟨hab, hba, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (f - a * b) * (f - a * b)
        = f * f - (a * b) * f - (f * (a * b) - (a * b) * (a * b)) := by noncomm_ring
    rw [h, hf, habf, hfab, hab]; abel
  · have h : (f - b * a) * (f - b * a)
        = f * f - (b * a) * f - (f * (b * a) - (b * a) * (b * a)) := by noncomm_ring
    rw [h, hf, hbaf, hfba, hba]; abel
  · have h : (f - b * a) * (b * a) = f * (b * a) - (b * a) * (b * a) := by noncomm_ring
    rw [h, hfba, hba]; abel
  · have h : (b * a) * (f - b * a) = (b * a) * f - (b * a) * (b * a) := by noncomm_ring
    rw [h, hbaf, hba]; abel
  · have h : (f - a * b) * (a * b) = f * (a * b) - (a * b) * (a * b) := by noncomm_ring
    rw [h, hfab, hab]; abel
  · have h : (a * b) * (f - a * b) = (a * b) * f - (a * b) * (a * b) := by noncomm_ring
    rw [h, habf, hab]; abel

/-- **The base of the ladder** (Ara's Lemma 1 for `i = 1`): one application of the exchange
property to `F = K ⊕ (R ∙ a b)` and `F = E ⊕ F∙a`. -/
theorem base (H : ∀ x : R, ∃ (m : ℕ) (y : R), 0 < m ∧ x ^ m = x ^ (m + 1) * y)
    (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a) (hfb : f * b = b) (hbf : b * f = b)
    (haba : a * b * a = a) (hbab : b * a * b = b) :
    Nonempty (Stage f a b 1) := by
  obtain ⟨hab, hba, hκ, hε, hεba, hbaε, _, _⟩ :=
    corner_facts hf hfa haf hfb hbf haba hbab
  have hκf : (f - a * b) * f = f - a * b := by
    have h : (f - a * b) * f = f * f - (a * b) * f := by noncomm_ring
    rw [h, hf, mul_assoc, hbf]
  have hsumε : (f - b * a) + b * a = f := by abel
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁q₂, hq₂q₁, hεq₁, hq₁ε, hbaq₂, hq₂ba, hinf, hsup⟩ :=
    exchange₂ H hf hκ hκf hε hba hεba hbaε hsumε
  -- split `F = K ⊕ (R ∙ (q₁ + q₂))`
  obtain ⟨k, s, hk, hs, hks, hsk, hksum, hfk, hfs, hKk, hSs⟩ :=
    exists_ortho_of_dec hf hinf hsup
  -- split `R ∙ s = R ∙ q₁ ⊕ R ∙ q₂`
  have hq₁q₂inf : (Ideal.span {q₁} : Ideal R) ⊓ Ideal.span {q₂} = ⊥ :=
    inf_span_of_ortho hq₁ hq₂ hq₁q₂
  have hq₁q₂sup : (Ideal.span {q₁} : Ideal R) ⊔ Ideal.span {q₂} = Ideal.span {s} := by
    rw [sup_span_of_ortho hq₁ hq₂ hq₁q₂ hq₂q₁, ← hSs]
  obtain ⟨d, c, hd, hc, hdc, hcd, hdcsum, hsd, hsc, hQ₁d, hQ₂c⟩ :=
    exists_ortho_of_dec hs hq₁q₂inf hq₁q₂sup
  have hds : d * s = d := by rw [← hdcsum, mul_add, hd, hdc, add_zero]
  have hcs : c * s = c := by rw [← hdcsum, mul_add, hc, hcd, zero_add]
  have hkd : k * d = 0 := by rw [← hsd, ← mul_assoc, hks, zero_mul]
  have hdk : d * k = 0 := by rw [← hds, mul_assoc, hsk, mul_zero]
  have hkc : k * c = 0 := by rw [← hsc, ← mul_assoc, hks, zero_mul]
  have hck : c * k = 0 := by rw [← hcs, mul_assoc, hsk, mul_zero]
  -- the complement of `q₁` inside `E`
  have hq₁' : ((f - b * a) - q₁) * ((f - b * a) - q₁) = (f - b * a) - q₁ := by
    have h : ((f - b * a) - q₁) * ((f - b * a) - q₁)
        = (f - b * a) * (f - b * a) - q₁ * (f - b * a)
          - ((f - b * a) * q₁ - q₁ * q₁) := by noncomm_ring
    rw [h, hε, hq₁ε, hεq₁, hq₁]; abel
  have hq₁orth : q₁ * ((f - b * a) - q₁) = 0 := by
    have h : q₁ * ((f - b * a) - q₁) = q₁ * (f - b * a) - q₁ * q₁ := by noncomm_ring
    rw [h, hq₁ε, hq₁]; abel
  have hq₁orth' : ((f - b * a) - q₁) * q₁ = 0 := by
    have h : ((f - b * a) - q₁) * q₁ = (f - b * a) * q₁ - q₁ * q₁ := by noncomm_ring
    rw [h, hεq₁, hq₁]; abel
  have hDD' : (Ideal.span {d} : Ideal R) ⊔ Ideal.span {(f - b * a) - q₁}
      = Ideal.span {f - b * a} := by
    rw [← hQ₁d, sup_span_of_ortho hq₁ hq₁' hq₁orth hq₁orth']
    have hq : q₁ + ((f - b * a) - q₁) = f - b * a := by abel
    rw [hq]
  have hDD'inf : (Ideal.span {d} : Ideal R) ⊓ Ideal.span {(f - b * a) - q₁} = ⊥ := by
    rw [← hQ₁d]; exact inf_span_of_ortho hq₁ hq₁' hq₁orth
  have hzero : mulRight (Ideal.span {(0 : R)} : Ideal R) a = ⊥ := by
    rw [mulRight_span, zero_mul]
    simp
  have hle : (Ideal.span {q₂} : Ideal R) ≤ Ideal.span {b * a} := (span_le_iff hba).mpr hq₂ba
  have hcmem : c ∈ (Ideal.span {b * a} : Ideal R) := by
    refine hle ?_
    rw [hQ₂c]
    exact Ideal.mem_span_singleton_self c
  have hcba : c * (b * a) = c := (mem_span_idem hba).mp hcmem
  have h0 : (Ideal.span {(0 : R)} : Ideal R) = ⊥ := by simp
  refine ⟨{
    k := k, g := 0, d := d, c := c
    D' := Ideal.span {(f - b * a) - q₁}
    v := f - b * a
    hk := hk, hg := by simp, hd := hd, hc := hc
    hkg := by simp, hgk := by simp, hkd := hkd, hdk := hdk, hkc := hkc, hck := hck
    hgd := by simp, hdg := by simp, hgc := by simp, hcg := by simp, hdc := hdc, hcd := hcd
    hsum := by rw [← hksum, ← hdcsum]; abel
    hkspan := hKk.symm
    hEinf := by rw [hzero, inf_bot_eq]
    hEsup := by rw [hzero, sup_bot_eq, h0, bot_sup_eq, hDD']
    hHD' := by rw [zero_add]; exact hDD'inf
    hv := hε
    hDD'inf := hDD'inf
    hDD'sup := hDD'
    hJ4 := by rw [hDD']; exact SEquiv.refl hε
    hJ5 := ⟨c * b, by rw [pow_one, mul_assoc]; exact hcba.symm⟩ }⟩

/-- **The second decomposition at a stage of the ladder.**

From `F = K ⊕ G ⊕ D ⊕ C` and the telescoped invariant `E ⊕ G∙a = G ⊔ D ⊔ D'`, Ara's
`R = E ⊕ aR` refines to `F = H ⊕ D' ⊕ D∙a ⊕ C∙a` with `H = G ⊔ D`, produced here as four
pairwise orthogonal idempotents summing to `f`.  Also recorded: the injectivity of right
multiplication by `a` off `K`, and the disjointness `E ⊓ (G∙a ⊔ D∙a) = ⊥` that the next stage's
invariant needs. -/
theorem second_decomp (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbf : b * f = b) (haba : a * b * a = a) (hbab : b * a * b = b)
    {n : ℕ} (S : Stage f a b n) :
    (∀ z ∈ (Ideal.span {S.g + S.d + S.c} : Ideal R), z * a = 0 → z = 0) ∧
    (Ideal.span {f - b * a} : Ideal R) ⊓
        (mulRight (Ideal.span {S.g}) a ⊔ mulRight (Ideal.span {S.d}) a) = ⊥ ∧
    ∃ p t₁ t₂ t₃ : R,
      p * p = p ∧ t₁ * t₁ = t₁ ∧ t₂ * t₂ = t₂ ∧ t₃ * t₃ = t₃ ∧
      p * t₁ = 0 ∧ t₁ * p = 0 ∧ p * t₂ = 0 ∧ t₂ * p = 0 ∧ p * t₃ = 0 ∧ t₃ * p = 0 ∧
      t₁ * t₂ = 0 ∧ t₂ * t₁ = 0 ∧ t₁ * t₃ = 0 ∧ t₃ * t₁ = 0 ∧ t₂ * t₃ = 0 ∧ t₃ * t₂ = 0 ∧
      p + t₁ + t₂ + t₃ = f ∧
      (Ideal.span {S.g} : Ideal R) ⊔ Ideal.span {S.d} = Ideal.span {p} ∧
      S.D' = (Ideal.span {t₁} : Ideal R) ∧
      mulRight (Ideal.span {S.d}) a = (Ideal.span {t₂} : Ideal R) ∧
      mulRight (Ideal.span {S.c}) a = (Ideal.span {t₃} : Ideal R) := by
  obtain ⟨hab, hba, hκ, hε, hεba, hbaε, _, _⟩ := corner_facts hf hfa haf hfb hbf haba hbab
  obtain ⟨k, g, d, c, D', v, hk, hg, hd, hc, hkg, hgk, hkd, hdk, hkc, hck, hgd, hdg, hgc,
    hcg, hdc, hcd, hsum, hkspan, hEinf, hEsup, hHD', hv, hDD'inf, hDD'sup, hJ4, hJ5⟩ := S
  simp only at *
  -- corner identities
  have hkf : k * f = k := by
    rw [← hsum]
    have h : k * (k + g + d + c) = k * k + k * g + k * d + k * c := by noncomm_ring
    rw [h, hk, hkg, hkd, hkc]; abel
  have hdcidem : (d + c) * (d + c) = d + c := add_idem_of_ortho hd hc hdc hcd
  have hgdc : (g + (d + c)) * (g + (d + c)) = g + (d + c) := by
    refine add_idem_of_ortho hg hdcidem ?_ ?_
    · rw [mul_add, hgd, hgc, add_zero]
    · rw [add_mul, hdg, hcg, add_zero]
  have hku : k * (g + (d + c)) = 0 := by
    rw [mul_add, mul_add, hkg, hkd, hkc]; simp
  have huk : (g + (d + c)) * k = 0 := by
    rw [add_mul, add_mul, hgk, hdk, hck]; simp
  have hksum : k + (g + (d + c)) = f := by rw [← hsum]; abel
  have huf : (g + (d + c)) * f = g + (d + c) := by
    rw [← hksum]
    have h : (g + (d + c)) * (k + (g + (d + c)))
        = (g + (d + c)) * k + (g + (d + c)) * (g + (d + c)) := by noncomm_ring
    rw [h, huk, hgdc]; abel
  have hgdceq : g + (d + c) = g + d + c := by abel
  have hspan_gdc : (Ideal.span {g + (d + c)} : Ideal R) = Ideal.span {g + d + c} := by
    rw [hgdceq]
  -- `k a = 0`
  have hkκ : k * (f - a * b) = k :=
    (mem_span_idem hκ).mp (by rw [← hkspan]; exact Ideal.mem_span_singleton_self k)
  have hka : k * a = 0 := (mem_kernel_iff haba hfa hkf).mpr hkκ
  -- injectivity of `· a` off `K`
  have hinj : ∀ z ∈ (Ideal.span {g + d + c} : Ideal R), z * a = 0 → z = 0 := by
    intro z hz hza
    rw [← hspan_gdc] at hz
    have hzu : z * (g + (d + c)) = z := (mem_span_idem hgdc).mp hz
    have hzf : z * f = z := by
      calc z * f = (z * (g + (d + c))) * f := by rw [hzu]
        _ = z * ((g + (d + c)) * f) := by simp only [mul_assoc]
        _ = z := by rw [huf, hzu]
    have hzκ : z * (f - a * b) = z := (mem_kernel_iff haba hfa hzf).mp hza
    have hzk : z * k = z := by
      refine (mem_span_idem hk).mp ?_
      rw [hkspan]
      exact (mem_span_idem hκ).mpr hzκ
    calc z = z * (g + (d + c)) := hzu.symm
      _ = (z * k) * (g + (d + c)) := by rw [hzk]
      _ = z * (k * (g + (d + c))) := by simp only [mul_assoc]
      _ = 0 := by rw [hku, mul_zero]
  -- the image of `F` under `· a`
  have hspanF : (Ideal.span {k} : Ideal R) ⊔ Ideal.span {g + (d + c)} = Ideal.span {f} := by
    rw [sup_span_of_ortho hk hgdc hku huk, hksum]
  have hspanU : (Ideal.span {g} : Ideal R) ⊔ Ideal.span {d + c} = Ideal.span {g + (d + c)} :=
    sup_span_of_ortho hg hdcidem (by rw [mul_add, hgd, hgc, add_zero])
      (by rw [add_mul, hdg, hcg, add_zero])
  have hspanDC : (Ideal.span {d} : Ideal R) ⊔ Ideal.span {c} = Ideal.span {d + c} :=
    sup_span_of_ortho hd hc hdc hcd
  have hKa : mulRight (Ideal.span {k} : Ideal R) a = ⊥ := by
    rw [mulRight_span, hka]; simp
  have hFa : mulRight (Ideal.span {f} : Ideal R) a = Ideal.span {b * a} := by
    rw [mulRight_span, hfa]
    refine le_antisymm ((span_le_iff hba).mpr ?_) ?_
    · rw [← mul_assoc]; exact haba
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩
  have hbaeq : (Ideal.span {b * a} : Ideal R)
      = mulRight (Ideal.span {g}) a ⊔ (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a)
      := by
    rw [← hFa, ← hspanF, mulRight_sup, hKa, bot_sup_eq, ← hspanU, mulRight_sup, ← hspanDC,
      mulRight_sup]
  -- independence of the three images
  have hinjU : ∀ z ∈ (Ideal.span {g} : Ideal R) ⊔ (Ideal.span {d} ⊔ Ideal.span {c}),
      z * a = 0 → z = 0 := by
    intro z hz
    exact hinj z (by rwa [hspanDC, hspanU, hspan_gdc] at hz)
  have hinjDC : ∀ z ∈ (Ideal.span {d} : Ideal R) ⊔ Ideal.span {c}, z * a = 0 → z = 0 := by
    intro z hz
    refine hinjU z ?_
    exact Submodule.mem_sup_right hz
  have hgdcorth : g * (d + c) = 0 := by rw [mul_add, hgd, hgc, add_zero]
  have hginf : (Ideal.span {g} : Ideal R) ⊓ ((Ideal.span {d} : Ideal R) ⊔ Ideal.span {c})
      = ⊥ := by
    rw [hspanDC]; exact inf_span_of_ortho hg hdcidem hgdcorth
  have hGaRest0 : mulRight (Ideal.span {g} : Ideal R) a ⊓
      mulRight ((Ideal.span {d} : Ideal R) ⊔ Ideal.span {c}) a = ⊥ :=
    mulRight_inf_bot a hinjU hginf
  have hGaRest : mulRight (Ideal.span {g} : Ideal R) a ⊓
      (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a) = ⊥ := by
    rwa [mulRight_sup] at hGaRest0
  have hDaCa : mulRight (Ideal.span {d} : Ideal R) a ⊓ mulRight (Ideal.span {c}) a = ⊥ :=
    mulRight_inf_bot a hinjDC (inf_span_of_ortho hd hc hdc)
  -- `E ⊕ F∙a = F`
  have hEbainf : (Ideal.span {f - b * a} : Ideal R) ⊓ Ideal.span {b * a} = ⊥ :=
    inf_span_of_ortho hε hba hεba
  have hEbasup : (Ideal.span {f - b * a} : Ideal R) ⊔ Ideal.span {b * a} = Ideal.span {f} := by
    rw [sup_span_of_ortho hε hba hεba hbaε]
    have : f - b * a + b * a = f := by abel
    rw [this]
  have hEGaDa : (Ideal.span {f - b * a} : Ideal R) ⊓
      (mulRight (Ideal.span {g}) a ⊔ mulRight (Ideal.span {d}) a) = ⊥ := by
    refine le_bot_iff.mp (le_trans (inf_le_inf_left _ ?_) (le_of_eq hEbainf))
    rw [hbaeq]
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  refine ⟨hinj, hEGaDa, ?_⟩
  -- `(ii-a)`: `F = W ⊕ D∙a ⊕ C∙a`
  have hWrest : ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {d} ⊔ D') ⊓
      (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a) = ⊥ := by
    rw [← hEsup]
    refine inf_sup_bot_left ?_ hGaRest
    rw [← hbaeq]
    exact hEbainf
  have hWsup : ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {d} ⊔ D') ⊔
      (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a) = Ideal.span {f} := by
    rw [← hEsup, sup_assoc, ← hbaeq]
    exact hEbasup
  have hHD'' : ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {d}) ⊓ D' = ⊥ := by
    rw [sup_span_of_ortho hg hd hgd hdg]; exact hHD'
  have hHrest : ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {d}) ⊓
      (D' ⊔ (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a)) = ⊥ :=
    inf_sup_bot_right hWrest hHD''
  have hHsup : ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {d}) ⊔
      (D' ⊔ (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a)) = Ideal.span {f} := by
    rw [← sup_assoc]; exact hWsup
  obtain ⟨p, w, hp, hw, hpw, hwp, hpwsum, hfp, hfw, hHp, hWw⟩ :=
    exists_ortho_of_dec hf hHrest hHsup
  have hD'rest : D' ⊓ (mulRight (Ideal.span {d}) a ⊔ mulRight (Ideal.span {c}) a) = ⊥ :=
    le_bot_iff.mp (hWrest ▸ inf_le_inf_right _ (le_sup_right))
  obtain ⟨t₁, s, ht₁, hs, ht₁s, hst₁, ht₁ssum, hwt₁, hws, hD't₁, hSs⟩ :=
    exists_ortho_of_dec hw hD'rest hWw
  obtain ⟨t₂, t₃, ht₂, ht₃, ht₂₃, ht₃₂, ht₂₃sum, hst₂, hst₃, hDat₂, hCat₃⟩ :=
    exists_ortho_of_dec hs hDaCa hSs
  -- orthogonality
  have ht₁w : t₁ * w = t₁ := by rw [← ht₁ssum, mul_add, ht₁, ht₁s, add_zero]
  have hsw : s * w = s := by rw [← ht₁ssum, mul_add, hs, hst₁, zero_add]
  have ht₂s : t₂ * s = t₂ := by rw [← ht₂₃sum, mul_add, ht₂, ht₂₃, add_zero]
  have ht₃s : t₃ * s = t₃ := by rw [← ht₂₃sum, mul_add, ht₃, ht₃₂, zero_add]
  have hwt₂ : w * t₂ = t₂ := by rw [← hst₂, ← mul_assoc, hws]
  have hwt₃ : w * t₃ = t₃ := by rw [← hst₃, ← mul_assoc, hws]
  have ht₂w : t₂ * w = t₂ := by rw [← ht₂s, mul_assoc, hsw]
  have ht₃w : t₃ * w = t₃ := by rw [← ht₃s, mul_assoc, hsw]
  refine ⟨p, t₁, t₂, t₃, hp, ht₁, ht₂, ht₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hHp, hD't₁, hDat₂, hCat₃⟩
  · rw [← hwt₁, ← mul_assoc, hpw, zero_mul]
  · rw [← ht₁w, mul_assoc, hwp, mul_zero]
  · rw [← hwt₂, ← mul_assoc, hpw, zero_mul]
  · rw [← ht₂w, mul_assoc, hwp, mul_zero]
  · rw [← hwt₃, ← mul_assoc, hpw, zero_mul]
  · rw [← ht₃w, mul_assoc, hwp, mul_zero]
  · rw [← hst₂, ← mul_assoc, ht₁s, zero_mul]
  · rw [← ht₂s, mul_assoc, hst₁, mul_zero]
  · rw [← hst₃, ← mul_assoc, ht₁s, zero_mul]
  · rw [← ht₃s, mul_assoc, hst₁, mul_zero]
  · exact ht₂₃
  · exact ht₃₂
  · have hre : p + t₁ + t₂ + t₃ = p + (t₁ + (t₂ + t₃)) := by abel
    rw [hre, ht₂₃sum, ht₁ssum, hpwsum]


/-- A four-fold splitting of `R ∙ f` yields four pairwise orthogonal idempotents summing to
`f`. -/
theorem exists_ortho_of_dec₄ {f : R} (hf : f * f = f) {X₁ X₂ X₃ X₄ : Ideal R}
    (h1 : X₁ ⊓ (X₂ ⊔ (X₃ ⊔ X₄)) = ⊥) (h1' : X₁ ⊔ (X₂ ⊔ (X₃ ⊔ X₄)) = Ideal.span {f})
    (h2 : X₂ ⊓ (X₃ ⊔ X₄) = ⊥) (h3 : X₃ ⊓ X₄ = ⊥) :
    ∃ x₁ x₂ x₃ x₄ : R, x₁ * x₁ = x₁ ∧ x₂ * x₂ = x₂ ∧ x₃ * x₃ = x₃ ∧ x₄ * x₄ = x₄ ∧
      x₁ * x₂ = 0 ∧ x₂ * x₁ = 0 ∧ x₁ * x₃ = 0 ∧ x₃ * x₁ = 0 ∧ x₁ * x₄ = 0 ∧ x₄ * x₁ = 0 ∧
      x₂ * x₃ = 0 ∧ x₃ * x₂ = 0 ∧ x₂ * x₄ = 0 ∧ x₄ * x₂ = 0 ∧ x₃ * x₄ = 0 ∧ x₄ * x₃ = 0 ∧
      x₁ + x₂ + x₃ + x₄ = f ∧
      X₁ = Ideal.span {x₁} ∧ X₂ = Ideal.span {x₂} ∧ X₃ = Ideal.span {x₃} ∧
        X₄ = Ideal.span {x₄} := by
  obtain ⟨x₁, u₁, hx₁, hu₁, hx₁u₁, hu₁x₁, hsum₁, _, _, hX₁, hU₁⟩ :=
    exists_ortho_of_dec hf h1 h1'
  obtain ⟨x₂, u₂, hx₂, hu₂, hx₂u₂, hu₂x₂, hsum₂, hu₁x₂, hu₁u₂, hX₂, hU₂⟩ :=
    exists_ortho_of_dec hu₁ h2 hU₁
  obtain ⟨x₃, x₄, hx₃, hx₄, hx₃x₄, hx₄x₃, hsum₃, hu₂x₃, hu₂x₄, hX₃, hX₄⟩ :=
    exists_ortho_of_dec hu₂ h3 hU₂
  have hx₂u₁ : x₂ * u₁ = x₂ := by rw [← hsum₂, mul_add, hx₂, hx₂u₂, add_zero]
  have hu₂u₁ : u₂ * u₁ = u₂ := by rw [← hsum₂, mul_add, hu₂, hu₂x₂, zero_add]
  have hx₃u₂ : x₃ * u₂ = x₃ := by rw [← hsum₃, mul_add, hx₃, hx₃x₄, add_zero]
  have hx₄u₂ : x₄ * u₂ = x₄ := by rw [← hsum₃, mul_add, hx₄, hx₄x₃, zero_add]
  have hx₃u₁ : x₃ * u₁ = x₃ := by rw [← hx₃u₂, mul_assoc, hu₂u₁]
  have hx₄u₁ : x₄ * u₁ = x₄ := by rw [← hx₄u₂, mul_assoc, hu₂u₁]
  have hu₁x₃ : u₁ * x₃ = x₃ := by rw [← hu₂x₃, ← mul_assoc, hu₁u₂]
  have hu₁x₄ : u₁ * x₄ = x₄ := by rw [← hu₂x₄, ← mul_assoc, hu₁u₂]
  refine ⟨x₁, x₂, x₃, x₄, hx₁, hx₂, hx₃, hx₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hx₃x₄, hx₄x₃, ?_, hX₁, hX₂, hX₃, hX₄⟩
  · rw [← hu₁x₂, ← mul_assoc, hx₁u₁, zero_mul]
  · rw [← hx₂u₁, mul_assoc, hu₁x₁, mul_zero]
  · rw [← hu₁x₃, ← mul_assoc, hx₁u₁, zero_mul]
  · rw [← hx₃u₁, mul_assoc, hu₁x₁, mul_zero]
  · rw [← hu₁x₄, ← mul_assoc, hx₁u₁, zero_mul]
  · rw [← hx₄u₁, mul_assoc, hu₁x₁, mul_zero]
  · rw [← hu₂x₃, ← mul_assoc, hx₂u₂, zero_mul]
  · rw [← hx₃u₂, mul_assoc, hu₂x₂, mul_zero]
  · rw [← hu₂x₄, ← mul_assoc, hx₂u₂, zero_mul]
  · rw [← hx₄u₂, mul_assoc, hu₂x₂, mul_zero]
  · have hre : x₁ + x₂ + x₃ + x₄ = x₁ + (x₂ + (x₃ + x₄)) := by abel
    rw [hre, hsum₃, hsum₂, hsum₁]

/-- Splitting off a sub-idempotent of an idempotent. -/
theorem sub_idem {t q : R} (ht : t * t = t) (hq : q * q = q) (htq : t * q = q)
    (hqt : q * t = q) :
    (t - q) * (t - q) = t - q ∧ q * (t - q) = 0 ∧ (t - q) * q = 0 ∧
      t * (t - q) = t - q ∧ (t - q) * t = t - q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (t - q) * (t - q) = t * t - q * t - (t * q - q * q) := by noncomm_ring
    rw [h, ht, hq, htq, hqt]; abel
  · have h : q * (t - q) = q * t - q * q := by noncomm_ring
    rw [h, hqt, hq]; abel
  · have h : (t - q) * q = t * q - q * q := by noncomm_ring
    rw [h, htq, hq]; abel
  · have h : t * (t - q) = t * t - t * q := by noncomm_ring
    rw [h, ht, htq]
  · have h : (t - q) * t = t * t - q * t := by noncomm_ring
    rw [h, ht, hqt]

/-- Elements of orthogonal corners are orthogonal. -/
theorem ortho_of_corner {t t' x x' : R} (hxt : x * t = x) (htx' : t' * x' = x')
    (h : t * t' = 0) : x * x' = 0 := by
  calc x * x' = (x * t) * (t' * x') := by rw [hxt, htx']
    _ = x * (t * t') * x' := by simp only [mul_assoc]
    _ = 0 := by rw [h]; simp



theorem add_mul_zero {x₁ x₂ y : R} (h₁ : x₁ * y = 0) (h₂ : x₂ * y = 0) : (x₁ + x₂) * y = 0 := by
  rw [add_mul, h₁, h₂]; simp

theorem mul_add_zero {x y₁ y₂ : R} (h₁ : x * y₁ = 0) (h₂ : x * y₂ = 0) : x * (y₁ + y₂) = 0 := by
  rw [mul_add, h₁, h₂]; simp

/-- Both halves of an orthogonal splitting of `f` are fixed by `f`. -/
theorem mul_f_of_split {x y : R} (hx : x * x = x) (hy : y * y = y) (hxy : x * y = 0)
    (hyx : y * x = 0) (hsum : x + y = f) :
    x * f = x ∧ f * x = x ∧ y * f = y ∧ f * y = y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hsum]
  · rw [mul_add, hx, hxy, add_zero]
  · rw [add_mul, hx, hyx, add_zero]
  · rw [mul_add, hy, hyx, zero_add]
  · rw [add_mul, hy, hxy, zero_add]

/-- Project the two summands of `span {k + c}` onto the complementary summand `span {w}`,
and choose an idempotent generating the image of `span {k}`. -/
private theorem exists_projected_idempotent {k c j p w f : R}
    (hk : k * k = k) (hc : c * c = c) (hgdidem : j * j = j)
    (hp : p * p = p) (hw : w * w = w)
    (hkc : k * c = 0) (hck : c * k = 0)
    (hkcgd : (k + c) * j = 0) (hgdkc : j * (k + c) = 0)
    (hkcsum : k + c + j = f) (hpwsum : p + w = f) (hpw : p * w = 0)
    (hpgd : (Ideal.span {j} : Ideal R) = Ideal.span {p}) :
    ∃ m : R, m * m = m ∧ w * m = m ∧ m * w = m ∧
      mulRight (Ideal.span {k}) w = Ideal.span {m} := by
  have hgdp : j * p = j :=
    (mem_span_idem hp).mp (by rw [← hpgd]; exact Ideal.mem_span_singleton_self _)
  have hfw : f * w = w := by rw [← hpwsum, add_mul, hpw, hw, zero_add]
  have hgdw : j * w = 0 := by rw [← hgdp, mul_assoc, hpw, mul_zero]
  -- injectivity of `· w` on `K ⊔ C`
  have hkcidem : (k + c) * (k + c) = k + c := add_idem_of_ortho hk hc hkc hck
  have hkcspan : (Ideal.span {k} : Ideal R) ⊔ Ideal.span {c} = Ideal.span {k + c} :=
    sup_span_of_ortho hk hc hkc hck
  have hkcf : (k + c) * f = k + c := by rw [← hkcsum, mul_add, hkcidem, hkcgd, add_zero]
  have hinjw : ∀ z ∈ (Ideal.span {k} : Ideal R) ⊔ Ideal.span {c},
      z * w = 0 → z = 0 := by
    intro z hz hzw
    rw [hkcspan] at hz
    have hzkc : z * (k + c) = z := (mem_span_idem hkcidem).mp hz
    have hzf : z * f = z := by
      calc z * f = (z * (k + c)) * f := by rw [hzkc]
        _ = z * ((k + c) * f) := by simp only [mul_assoc]
        _ = z := by rw [hkcf, hzkc]
    have hzp : z * p = z := by
      calc z * p = z * p + z * w := by rw [hzw, add_zero]
        _ = z * (p + w) := by noncomm_ring
        _ = z := by rw [hpwsum, hzf]
    have hzgd : z * j = z := by
      refine (mem_span_idem hgdidem).mp ?_
      rw [hpgd]
      exact (mem_span_idem hp).mpr hzp
    calc z = z * j := hzgd.symm
      _ = (z * (k + c)) * j := by rw [hzkc]
      _ = z * ((k + c) * j) := by simp only [mul_assoc]
      _ = 0 := by rw [hkcgd, mul_zero]
  -- the projection of `K` into `R ∙ w`
  have hPCsup : mulRight (Ideal.span {k} : Ideal R) w ⊔
      mulRight (Ideal.span {c}) w = Ideal.span {w} := by
    have h1 : mulRight (Ideal.span {f} : Ideal R) w = Ideal.span {w} := by
      rw [mulRight_span, hfw]
    have h2 : (Ideal.span {k + c} : Ideal R) ⊔ Ideal.span {j} = Ideal.span {f} := by
      rw [sup_span_of_ortho hkcidem hgdidem hkcgd hgdkc, hkcsum]
    have h3 : mulRight (Ideal.span {j} : Ideal R) w = ⊥ := by
      rw [mulRight_span, hgdw]; simp
    calc mulRight (Ideal.span {k} : Ideal R) w ⊔
          mulRight (Ideal.span {c}) w
        = mulRight ((Ideal.span {k} : Ideal R) ⊔ Ideal.span {c}) w :=
          (mulRight_sup _ _ _).symm
      _ = mulRight (Ideal.span {k + c} : Ideal R) w := by rw [hkcspan]
      _ = mulRight (Ideal.span {k + c} : Ideal R) w ⊔
            mulRight (Ideal.span {j} : Ideal R) w := by rw [h3, sup_bot_eq]
      _ = mulRight ((Ideal.span {k + c} : Ideal R) ⊔ Ideal.span {j}) w :=
          (mulRight_sup _ _ _).symm
      _ = mulRight (Ideal.span {f} : Ideal R) w := by rw [h2]
      _ = Ideal.span {w} := h1
  have hPCinf : mulRight (Ideal.span {k} : Ideal R) w ⊓
      mulRight (Ideal.span {c}) w = ⊥ :=
    mulRight_inf_bot _ hinjw (inf_span_of_ortho hk hc hkc)
  exact exists_idem_of_summand hw hPCinf hPCsup

/-- Idempotence and orthogonality of the partial sums of a three-way exchange refinement. -/
private structure RefinedSummands (p t₁ t₂ t₃ q₁ q₂ q₃ : R) where
  hq₃' : (t₃ - q₃) * (t₃ - q₃) = t₃ - q₃
  hq₃q₃' : q₃ * (t₃ - q₃) = 0
  hq₃'q₃ : (t₃ - q₃) * q₃ = 0
  hpq₃ : p * q₃ = 0
  hq₃p : q₃ * p = 0
  hpq₃' : p * (t₃ - q₃) = 0
  hq₃'p : (t₃ - q₃) * p = 0
  hq₁q₃' : q₁ * (t₃ - q₃) = 0
  hq₃'q₁ : (t₃ - q₃) * q₁ = 0
  hq₁'q₃ : (t₁ - q₁) * q₃ = 0
  hq₃q₁' : q₃ * (t₁ - q₁) = 0
  hq₂q₃' : q₂ * (t₃ - q₃) = 0
  hq₃'q₂ : (t₃ - q₃) * q₂ = 0
  hq₂'q₃ : (t₂ - q₂) * q₃ = 0
  hq₃q₂' : q₃ * (t₂ - q₂) = 0
  hA : (q₁ + q₂) * (q₁ + q₂) = q₁ + q₂
  hB : (t₁ - q₁ + (t₂ - q₂)) * (t₁ - q₁ + (t₂ - q₂)) = t₁ - q₁ + (t₂ - q₂)
  hAq₃ : (q₁ + q₂) * q₃ = 0
  hq₃A : q₃ * (q₁ + q₂) = 0
  hpA : p * (q₁ + q₂) = 0
  hAp : (q₁ + q₂) * p = 0
  hAB : (q₁ + q₂) * (t₁ - q₁ + (t₂ - q₂)) = 0
  hBA : (t₁ - q₁ + (t₂ - q₂)) * (q₁ + q₂) = 0
  hpB : p * (t₁ - q₁ + (t₂ - q₂)) = 0
  hBq₃' : (t₁ - q₁ + (t₂ - q₂)) * (t₃ - q₃) = 0
  hq₃'B : (t₃ - q₃) * (t₁ - q₁ + (t₂ - q₂)) = 0
  hpAidem : (p + (q₁ + q₂)) * (p + (q₁ + q₂)) = p + (q₁ + q₂)
  hpAB : (p + (q₁ + q₂)) * (t₁ - q₁ + (t₂ - q₂)) = 0
  hBpA : (t₁ - q₁ + (t₂ - q₂)) * (p + (q₁ + q₂)) = 0
  hspanQ : (Ideal.span {q₁ + q₂} : Ideal R) ⊔ Ideal.span {q₃} = Ideal.span {q₁ + q₂ + q₃}

private theorem refined_summands {p t₁ t₂ t₃ q₁ q₂ q₃ : R}
    (hp : p * p = p) (ht₁ : t₁ * t₁ = t₁) (ht₂ : t₂ * t₂ = t₂)
    (ht₃ : t₃ * t₃ = t₃)
    (hpt₁ : p * t₁ = 0) (ht₁p : t₁ * p = 0)
    (hpt₂ : p * t₂ = 0) (ht₂p : t₂ * p = 0)
    (hpt₃ : p * t₃ = 0) (ht₃p : t₃ * p = 0)
    (ht₁t₂ : t₁ * t₂ = 0) (ht₂t₁ : t₂ * t₁ = 0)
    (ht₁t₃ : t₁ * t₃ = 0) (ht₃t₁ : t₃ * t₁ = 0)
    (ht₂t₃ : t₂ * t₃ = 0) (ht₃t₂ : t₃ * t₂ = 0)
    (hq₁ : q₁ * q₁ = q₁) (hq₂ : q₂ * q₂ = q₂) (hq₃ : q₃ * q₃ = q₃)
    (ht₁q₁ : t₁ * q₁ = q₁) (hq₁t₁ : q₁ * t₁ = q₁)
    (ht₂q₂ : t₂ * q₂ = q₂) (hq₂t₂ : q₂ * t₂ = q₂)
    (ht₃q₃ : t₃ * q₃ = q₃) (hq₃t₃ : q₃ * t₃ = q₃) :
    RefinedSummands p t₁ t₂ t₃ q₁ q₂ q₃ := by
  obtain ⟨hq₁', hq₁q₁', hq₁'q₁, ht₁q₁', hq₁'t₁⟩ := sub_idem ht₁ hq₁ ht₁q₁ hq₁t₁
  obtain ⟨hq₂', hq₂q₂', hq₂'q₂, ht₂q₂', hq₂'t₂⟩ := sub_idem ht₂ hq₂ ht₂q₂ hq₂t₂
  obtain ⟨hq₃', hq₃q₃', hq₃'q₃, ht₃q₃', hq₃'t₃⟩ := sub_idem ht₃ hq₃ ht₃q₃ hq₃t₃
  -- orthogonality of the refined family
  have hpq₁ : p * q₁ = 0 := ortho_of_corner hp ht₁q₁ hpt₁
  have hq₁p : q₁ * p = 0 := ortho_of_corner hq₁t₁ hp ht₁p
  have hpq₂ : p * q₂ = 0 := ortho_of_corner hp ht₂q₂ hpt₂
  have hq₂p : q₂ * p = 0 := ortho_of_corner hq₂t₂ hp ht₂p
  have hpq₃ : p * q₃ = 0 := ortho_of_corner hp ht₃q₃ hpt₃
  have hq₃p : q₃ * p = 0 := ortho_of_corner hq₃t₃ hp ht₃p
  have hpq₁' : p * (t₁ - q₁) = 0 := ortho_of_corner hp ht₁q₁' hpt₁
  have hq₁'p : (t₁ - q₁) * p = 0 := ortho_of_corner hq₁'t₁ hp ht₁p
  have hpq₂' : p * (t₂ - q₂) = 0 := ortho_of_corner hp ht₂q₂' hpt₂
  have hq₂'p : (t₂ - q₂) * p = 0 := ortho_of_corner hq₂'t₂ hp ht₂p
  have hpq₃' : p * (t₃ - q₃) = 0 := ortho_of_corner hp ht₃q₃' hpt₃
  have hq₃'p : (t₃ - q₃) * p = 0 := ortho_of_corner hq₃'t₃ hp ht₃p
  have hq₁q₂ : q₁ * q₂ = 0 := ortho_of_corner hq₁t₁ ht₂q₂ ht₁t₂
  have hq₂q₁ : q₂ * q₁ = 0 := ortho_of_corner hq₂t₂ ht₁q₁ ht₂t₁
  have hq₁q₂' : q₁ * (t₂ - q₂) = 0 := ortho_of_corner hq₁t₁ ht₂q₂' ht₁t₂
  have hq₂'q₁ : (t₂ - q₂) * q₁ = 0 := ortho_of_corner hq₂'t₂ ht₁q₁ ht₂t₁
  have hq₁'q₂ : (t₁ - q₁) * q₂ = 0 := ortho_of_corner hq₁'t₁ ht₂q₂ ht₁t₂
  have hq₂q₁' : q₂ * (t₁ - q₁) = 0 := ortho_of_corner hq₂t₂ ht₁q₁' ht₂t₁
  have hq₁'q₂' : (t₁ - q₁) * (t₂ - q₂) = 0 := ortho_of_corner hq₁'t₁ ht₂q₂' ht₁t₂
  have hq₂'q₁' : (t₂ - q₂) * (t₁ - q₁) = 0 := ortho_of_corner hq₂'t₂ ht₁q₁' ht₂t₁
  have hq₁q₃ : q₁ * q₃ = 0 := ortho_of_corner hq₁t₁ ht₃q₃ ht₁t₃
  have hq₃q₁ : q₃ * q₁ = 0 := ortho_of_corner hq₃t₃ ht₁q₁ ht₃t₁
  have hq₁q₃' : q₁ * (t₃ - q₃) = 0 := ortho_of_corner hq₁t₁ ht₃q₃' ht₁t₃
  have hq₃'q₁ : (t₃ - q₃) * q₁ = 0 := ortho_of_corner hq₃'t₃ ht₁q₁ ht₃t₁
  have hq₁'q₃ : (t₁ - q₁) * q₃ = 0 := ortho_of_corner hq₁'t₁ ht₃q₃ ht₁t₃
  have hq₃q₁' : q₃ * (t₁ - q₁) = 0 := ortho_of_corner hq₃t₃ ht₁q₁' ht₃t₁
  have hq₁'q₃' : (t₁ - q₁) * (t₃ - q₃) = 0 := ortho_of_corner hq₁'t₁ ht₃q₃' ht₁t₃
  have hq₃'q₁' : (t₃ - q₃) * (t₁ - q₁) = 0 := ortho_of_corner hq₃'t₃ ht₁q₁' ht₃t₁
  have hq₂q₃ : q₂ * q₃ = 0 := ortho_of_corner hq₂t₂ ht₃q₃ ht₂t₃
  have hq₃q₂ : q₃ * q₂ = 0 := ortho_of_corner hq₃t₃ ht₂q₂ ht₃t₂
  have hq₂q₃' : q₂ * (t₃ - q₃) = 0 := ortho_of_corner hq₂t₂ ht₃q₃' ht₂t₃
  have hq₃'q₂ : (t₃ - q₃) * q₂ = 0 := ortho_of_corner hq₃'t₃ ht₂q₂ ht₃t₂
  have hq₂'q₃ : (t₂ - q₂) * q₃ = 0 := ortho_of_corner hq₂'t₂ ht₃q₃ ht₂t₃
  have hq₃q₂' : q₃ * (t₂ - q₂) = 0 := ortho_of_corner hq₃t₃ ht₂q₂' ht₃t₂
  have hq₂'q₃' : (t₂ - q₂) * (t₃ - q₃) = 0 := ortho_of_corner hq₂'t₂ ht₃q₃' ht₂t₃
  have hq₃'q₂' : (t₃ - q₃) * (t₂ - q₂) = 0 := ortho_of_corner hq₃'t₃ ht₂q₂' ht₃t₂
  -- composite idempotents
  have hA : (q₁ + q₂) * (q₁ + q₂) = q₁ + q₂ := add_idem_of_ortho hq₁ hq₂ hq₁q₂ hq₂q₁
  have hB : (t₁ - q₁ + (t₂ - q₂)) * (t₁ - q₁ + (t₂ - q₂)) = t₁ - q₁ + (t₂ - q₂) :=
    add_idem_of_ortho hq₁' hq₂' hq₁'q₂' hq₂'q₁'
  have hAq₃ : (q₁ + q₂) * q₃ = 0 := by rw [add_mul, hq₁q₃, hq₂q₃]; simp
  have hq₃A : q₃ * (q₁ + q₂) = 0 := by rw [mul_add, hq₃q₁, hq₃q₂]; simp
  have hpA : p * (q₁ + q₂) = 0 := by rw [mul_add, hpq₁, hpq₂]; simp
  have hAp : (q₁ + q₂) * p = 0 := by rw [add_mul, hq₁p, hq₂p]; simp
  have hAB : (q₁ + q₂) * (t₁ - q₁ + (t₂ - q₂)) = 0 := by
    rw [mul_add, add_mul, add_mul, hq₁q₁', hq₂q₁', hq₁q₂', hq₂q₂']; simp
  have hBA : (t₁ - q₁ + (t₂ - q₂)) * (q₁ + q₂) = 0 := by
    rw [mul_add, add_mul, add_mul, hq₁'q₁, hq₂'q₁, hq₁'q₂, hq₂'q₂]; simp
  have hpB : p * (t₁ - q₁ + (t₂ - q₂)) = 0 := by rw [mul_add, hpq₁', hpq₂']; simp
  have hBp : (t₁ - q₁ + (t₂ - q₂)) * p = 0 := by rw [add_mul, hq₁'p, hq₂'p]; simp
  have hBq₃' : (t₁ - q₁ + (t₂ - q₂)) * (t₃ - q₃) = 0 := by
    rw [add_mul, hq₁'q₃', hq₂'q₃']; simp
  have hq₃'B : (t₃ - q₃) * (t₁ - q₁ + (t₂ - q₂)) = 0 := by
    rw [mul_add, hq₃'q₁', hq₃'q₂']; simp
  have hpAidem : (p + (q₁ + q₂)) * (p + (q₁ + q₂)) = p + (q₁ + q₂) :=
    add_idem_of_ortho hp hA hpA hAp
  have hpAB : (p + (q₁ + q₂)) * (t₁ - q₁ + (t₂ - q₂)) = 0 := by
    rw [add_mul, hpB, hAB]; simp
  have hBpA : (t₁ - q₁ + (t₂ - q₂)) * (p + (q₁ + q₂)) = 0 := by
    rw [mul_add, hBp, hBA]; simp
  have hQ : (q₁ + q₂ + q₃) * (q₁ + q₂ + q₃) = q₁ + q₂ + q₃ := add_idem_of_ortho hA hq₃ hAq₃ hq₃A
  have hpQ : p * (q₁ + q₂ + q₃) = 0 := by rw [mul_add, hpA, hpq₃]; simp
  have hQp : (q₁ + q₂ + q₃) * p = 0 := by rw [add_mul, hAp, hq₃p]; simp
  have hspanA : (Ideal.span {q₁} : Ideal R) ⊔ Ideal.span {q₂} = Ideal.span {q₁ + q₂} :=
    sup_span_of_ortho hq₁ hq₂ hq₁q₂ hq₂q₁
  have hspanQ : (Ideal.span {q₁ + q₂} : Ideal R) ⊔ Ideal.span {q₃} = Ideal.span {q₁ + q₂ + q₃} :=
    sup_span_of_ortho hA hq₃ hAq₃ hq₃A
  exact ⟨hq₃', hq₃q₃', hq₃'q₃, hpq₃, hq₃p, hpq₃', hq₃'p, hq₁q₃', hq₃'q₁, hq₁'q₃, hq₃q₁', hq₂q₃',
    hq₃'q₂, hq₂'q₃, hq₃q₂', hA, hB, hAq₃, hq₃A, hpA, hAp, hAB, hBA, hpB, hBq₃', hq₃'B, hpAidem,
    hpAB, hBpA, hspanQ⟩

/-- The last old summand is equivalent to the two last new summands because their
complements span the same ideal. -/
private theorem last_summands_equiv {k g d c k₂ g₂ d₂ c₂ p : R}
    (hf : f * f = f) (hk : k * k = k) (hg : g * g = g) (hd : d * d = d) (hc : c * c = c)
    (hkg : k * g = 0) (hgk : g * k = 0) (hkd : k * d = 0) (hdk : d * k = 0)
    (hkc : k * c = 0) (hck : c * k = 0) (hgd : g * d = 0) (hdg : d * g = 0)
    (hgc : g * c = 0) (hcg : c * g = 0) (hdc : d * c = 0) (hcd : c * d = 0)
    (hsum : k + g + d + c = f) (hgdidem : (g + d) * (g + d) = g + d)
    (hkgd : k * (g + d) = 0) (hpgd : (Ideal.span {g + d} : Ideal R) = Ideal.span {p})
    (hk₂ : k₂ * k₂ = k₂) (hg₂ : g₂ * g₂ = g₂) (hd₂ : d₂ * d₂ = d₂) (hc₂ : c₂ * c₂ = c₂)
    (hk₂g₂ : k₂ * g₂ = 0) (hg₂k₂ : g₂ * k₂ = 0)
    (hk₂d₂ : k₂ * d₂ = 0) (hd₂k₂ : d₂ * k₂ = 0)
    (hk₂c₂ : k₂ * c₂ = 0) (hc₂k₂ : c₂ * k₂ = 0)
    (hg₂d₂ : g₂ * d₂ = 0) (hd₂g₂ : d₂ * g₂ = 0)
    (hg₂c₂ : g₂ * c₂ = 0) (hc₂g₂ : c₂ * g₂ = 0)
    (hd₂c₂ : d₂ * c₂ = 0) (hc₂d₂ : c₂ * d₂ = 0)
    (hsum₂ : k₂ + g₂ + d₂ + c₂ = f)
    (hK₂ : (Ideal.span {k} : Ideal R) = Ideal.span {k₂})
    (hG₂ : (Ideal.span {p} : Ideal R) = Ideal.span {g₂}) :
    SEquiv (Ideal.span {c} : Ideal R) (Ideal.span {d₂} ⊔ Ideal.span {c₂}) := by
  have hkgidem : (k + g) * (k + g) = k + g := add_idem_of_ortho hk hg hkg hgk
  have hkg_d : (k + g) * d = 0 := by rw [add_mul, hkd, hgd]; simp
  have hd_kg : d * (k + g) = 0 := by rw [mul_add, hdk, hdg]; simp
  have hkgdidem : (k + g + d) * (k + g + d) = k + g + d :=
    add_idem_of_ortho hkgidem hd hkg_d hd_kg
  have hkgd_c : (k + g + d) * c = 0 := by rw [add_mul, add_mul, hkc, hgc, hdc]; simp
  have hc_kgd : c * (k + g + d) = 0 := by rw [mul_add, mul_add, hck, hcg, hcd]; simp
  have hsumL : (k + g + d) + c = f := hsum
  obtain ⟨hL1, hL2, hL3, hL4⟩ := mul_f_of_split hkgdidem hc hkgd_c hc_kgd hsumL
  have hk₂g₂idem : (k₂ + g₂) * (k₂ + g₂) = k₂ + g₂ := add_idem_of_ortho hk₂ hg₂ hk₂g₂ hg₂k₂
  have hd₂c₂idem : (d₂ + c₂) * (d₂ + c₂) = d₂ + c₂ := add_idem_of_ortho hd₂ hc₂ hd₂c₂ hc₂d₂
  have hk₂g₂_d₂c₂ : (k₂ + g₂) * (d₂ + c₂) = 0 := by
    rw [mul_add, add_mul, add_mul, hk₂d₂, hg₂d₂, hk₂c₂, hg₂c₂]; simp
  have hd₂c₂_k₂g₂ : (d₂ + c₂) * (k₂ + g₂) = 0 := by
    rw [mul_add, add_mul, add_mul, hd₂k₂, hc₂k₂, hd₂g₂, hc₂g₂]; simp
  have hsumL' : (k₂ + g₂) + (d₂ + c₂) = f := by rw [← hsum₂]; abel
  obtain ⟨hM1, hM2, hM3, hM4⟩ :=
    mul_f_of_split hk₂g₂idem hd₂c₂idem hk₂g₂_d₂c₂ hd₂c₂_k₂g₂ hsumL'
  have hgdk : (g + d) * k = 0 := by rw [add_mul, hgk, hdk]; simp
  have hspanL : (Ideal.span {k + g + d} : Ideal R) = Ideal.span {k₂ + g₂} := by
    have e1 : (Ideal.span {k + g + d} : Ideal R) = Ideal.span {k} ⊔ Ideal.span {p} := by
      have hre : k + g + d = k + (g + d) := by abel
      rw [hre, ← sup_span_of_ortho hk hgdidem hkgd hgdk, hpgd]
    have e2 : (Ideal.span {k₂ + g₂} : Ideal R) = Ideal.span {k} ⊔ Ideal.span {p} := by
      rw [← sup_span_of_ortho hk₂ hg₂ hk₂g₂ hg₂k₂, ← hK₂, ← hG₂]
    rw [e1, e2]
  have hiq : IEquiv c (d₂ + c₂) :=
    IEquiv.of_common_complement hf hc hk₂g₂idem hd₂c₂idem hsumL hsumL' hL1 hM2 hM1 hL2
      hkgdidem hspanL
  exact ⟨c, d₂ + c₂, hiq, rfl, sup_span_of_ortho hd₂ hc₂ hd₂c₂ hc₂d₂⟩

/-- An ideal in the next stage is equivalent to the remaining complementary pieces. -/
private theorem kernel_remainder_equiv {k₂ g₂ d₂ c₂ p t₁ t₂ t₃ q₁ q₂ q₃ : R}
    (hf : f * f = f) (hk₂ : k₂ * k₂ = k₂) (hg₂ : g₂ * g₂ = g₂)
    (hd₂ : d₂ * d₂ = d₂) (hc₂ : c₂ * c₂ = c₂)
    (hk₂g₂ : k₂ * g₂ = 0) (hg₂k₂ : g₂ * k₂ = 0)
    (hk₂d₂ : k₂ * d₂ = 0) (hd₂k₂ : d₂ * k₂ = 0)
    (hk₂c₂ : k₂ * c₂ = 0) (hc₂k₂ : c₂ * k₂ = 0)
    (hg₂d₂ : g₂ * d₂ = 0) (hd₂g₂ : d₂ * g₂ = 0)
    (hg₂c₂ : g₂ * c₂ = 0) (hc₂g₂ : c₂ * g₂ = 0)
    (hd₂c₂ : d₂ * c₂ = 0) (hc₂d₂ : c₂ * d₂ = 0)
    (hsum₂ : k₂ + g₂ + d₂ + c₂ = f) (hpsum : p + t₁ + t₂ + t₃ = f)
    (hq₃ : q₃ * q₃ = q₃) (parts : RefinedSummands p t₁ t₂ t₃ q₁ q₂ q₃)
    (hspang₂d₂ : (Ideal.span {g₂} : Ideal R) ⊔ Ideal.span {d₂} = Ideal.span {g₂ + d₂})
    (hpAspan : (Ideal.span {g₂} : Ideal R) ⊔ Ideal.span {d₂} = Ideal.span {p + (q₁ + q₂)})
    (hC₂ : (Ideal.span {q₃} : Ideal R) = Ideal.span {c₂})
    (hFkspan : (Ideal.span {k₂} : Ideal R) = Ideal.span {f - a * b}) :
    SEquiv (Ideal.span {f - a * b} : Ideal R)
      (Ideal.span {t₁ - q₁ + (t₂ - q₂)} ⊔ Ideal.span {t₃ - q₃}) := by
  obtain ⟨hq₃', hq₃q₃', hq₃'q₃, hpq₃, hq₃p, hpq₃', hq₃'p, hq₁q₃', hq₃'q₁, hq₁'q₃, hq₃q₁', hq₂q₃',
    hq₃'q₂, hq₂'q₃, hq₃q₂', hA, hB, hAq₃, hq₃A, hpA, hAp, hAB, hBA, hpB, hBq₃', hq₃'B, hpAidem,
    hpAB, hBpA, hspanQ⟩ := parts
  have hg₂d₂idem : (g₂ + d₂) * (g₂ + d₂) = g₂ + d₂ := add_idem_of_ortho hg₂ hd₂ hg₂d₂ hd₂g₂
  have hg₂d₂_c₂ : (g₂ + d₂) * c₂ = 0 := by rw [add_mul, hg₂c₂, hd₂c₂]; simp
  have hc₂_g₂d₂ : c₂ * (g₂ + d₂) = 0 := by rw [mul_add, hc₂g₂, hc₂d₂]; simp
  have hPidem : (g₂ + d₂ + c₂) * (g₂ + d₂ + c₂) = g₂ + d₂ + c₂ :=
    add_idem_of_ortho hg₂d₂idem hc₂ hg₂d₂_c₂ hc₂_g₂d₂
  have hP_k₂ : (g₂ + d₂ + c₂) * k₂ = 0 := by rw [add_mul, add_mul, hg₂k₂, hd₂k₂, hc₂k₂]; simp
  have hk₂_P : k₂ * (g₂ + d₂ + c₂) = 0 := by rw [mul_add, mul_add, hk₂g₂, hk₂d₂, hk₂c₂]; simp
  have hsumP : (g₂ + d₂ + c₂) + k₂ = f := by rw [← hsum₂]; abel
  obtain ⟨hN1, hN2, hN3, hN4⟩ := mul_f_of_split hPidem hk₂ hP_k₂ hk₂_P hsumP
  have hpAq₃ : (p + (q₁ + q₂)) * q₃ = 0 := by rw [add_mul, hpq₃, hAq₃]; simp
  have hq₃pA : q₃ * (p + (q₁ + q₂)) = 0 := by rw [mul_add, hq₃p, hq₃A]; simp
  have hP'idem : (p + (q₁ + q₂) + q₃) * (p + (q₁ + q₂) + q₃) = p + (q₁ + q₂) + q₃ :=
    add_idem_of_ortho hpAidem hq₃ hpAq₃ hq₃pA
  have hQ'idem : (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃)) * (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃))
      = t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃) := add_idem_of_ortho hB hq₃' hBq₃' hq₃'B
  have hq₃B' : q₃ * (t₁ - q₁ + (t₂ - q₂)) = 0 := by rw [mul_add, hq₃q₁', hq₃q₂']; simp
  have hB'q₃ : (t₁ - q₁ + (t₂ - q₂)) * q₃ = 0 := by rw [add_mul, hq₁'q₃, hq₂'q₃]; simp
  have hAq₃' : (q₁ + q₂) * (t₃ - q₃) = 0 := by rw [add_mul, hq₁q₃', hq₂q₃']; simp
  have hq₃'A : (t₃ - q₃) * (q₁ + q₂) = 0 := by rw [mul_add, hq₃'q₁, hq₃'q₂]; simp
  have hP'Q' : (p + (q₁ + q₂) + q₃) * (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃)) = 0 :=
    add_mul_zero (add_mul_zero (mul_add_zero hpB hpq₃') (mul_add_zero hAB hAq₃'))
      (mul_add_zero hq₃B' hq₃q₃')
  have hQ'P' : (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃)) * (p + (q₁ + q₂) + q₃) = 0 :=
    add_mul_zero (mul_add_zero hBpA hB'q₃)
      (mul_add_zero (mul_add_zero hq₃'p hq₃'A) hq₃'q₃)
  have hsumP' : (p + (q₁ + q₂) + q₃) + (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃)) = f := by
    rw [← hpsum]; abel
  obtain ⟨hO1, hO2, hO3, hO4⟩ := mul_f_of_split hP'idem hQ'idem hP'Q' hQ'P' hsumP'
  have hspanP : (Ideal.span {g₂ + d₂ + c₂} : Ideal R) = Ideal.span {p + (q₁ + q₂) + q₃} := by
    have e1 : (Ideal.span {g₂ + d₂ + c₂} : Ideal R)
        = Ideal.span {g₂ + d₂} ⊔ Ideal.span {c₂} :=
      (sup_span_of_ortho hg₂d₂idem hc₂ hg₂d₂_c₂ hc₂_g₂d₂).symm
    have e2 : (Ideal.span {g₂ + d₂} : Ideal R) = Ideal.span {p + (q₁ + q₂)} := by
      rw [← hspang₂d₂, hpAspan]
    have e3 : (Ideal.span {p + (q₁ + q₂) + q₃} : Ideal R)
        = Ideal.span {p + (q₁ + q₂)} ⊔ Ideal.span {q₃} :=
      (sup_span_of_ortho hpAidem hq₃ hpAq₃ hq₃pA).symm
    rw [e1, e2, e3, hC₂]
  have hiq : IEquiv k₂ (t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃)) :=
    IEquiv.of_common_complement hf hk₂ hP'idem hQ'idem hsumP hsumP' hN1 hO2 hO1 hN2
      hPidem hspanP
  exact ⟨k₂, t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃), hiq, hFkspan.symm,
    sup_span_of_ortho hB hq₃' hBq₃' hq₃'B⟩

/-- **One rung of Ara's ladder.** -/
theorem step (H : ∀ x : R, ∃ (m : ℕ) (y : R), 0 < m ∧ x ^ m = x ^ (m + 1) * y)
    (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbf : b * f = b) (haba : a * b * a = a) (hbab : b * a * b = b)
    {n : ℕ} (S : Stage f a b n) :
    ∃ (T : Stage f a b (n + 1)) (C' : Ideal R),
      SEquiv (Ideal.span {S.c} : Ideal R) (Ideal.span {T.d} ⊔ Ideal.span {T.c}) ∧
      SEquiv (Ideal.span {S.c} : Ideal R) (Ideal.span {T.c} ⊔ C') ∧
      SEquiv (Ideal.span {f - a * b} : Ideal R) (T.D' ⊔ C') ∧
      T.D' ⊓ C' = ⊥ ∧ ∃ u : R, u * u = u ∧ T.D' ⊔ C' = Ideal.span {u} := by
  obtain ⟨hinj, hEGaDa, p, t₁, t₂, t₃, hp, ht₁, ht₂, ht₃, hpt₁, ht₁p, hpt₂, ht₂p, hpt₃, ht₃p,
    ht₁t₂, ht₂t₁, ht₁t₃, ht₃t₁, ht₂t₃, ht₃t₂, hpsum, hHp, hD't₁, hDat₂, hCat₃⟩ :=
    second_decomp hf hfa haf hfb hbf haba hbab S
  obtain ⟨k, g, d, c, D', v, hk, hg, hd, hc, hkg, hgk, hkd, hdk, hkc, hck, hgd, hdg, hgc,
    hcg, hdc, hcd, hsum, hkspan, hEinf, hEsup, hHD', hv, hDD'inf, hDD'sup, hJ4, hJ5⟩ := S
  simp only at *
  -- `w = t₁ + t₂ + t₃`
  have ht₁₂ : (t₁ + t₂) * (t₁ + t₂) = t₁ + t₂ := add_idem_of_ortho ht₁ ht₂ ht₁t₂ ht₂t₁
  have ht₁₂t₃ : (t₁ + t₂) * t₃ = 0 := by rw [add_mul, ht₁t₃, ht₂t₃]; simp
  have ht₃t₁₂ : t₃ * (t₁ + t₂) = 0 := by rw [mul_add, ht₃t₁, ht₃t₂]; simp
  have hw : (t₁ + t₂ + t₃) * (t₁ + t₂ + t₃) = t₁ + t₂ + t₃ :=
    add_idem_of_ortho ht₁₂ ht₃ ht₁₂t₃ ht₃t₁₂
  have hpw : p * (t₁ + t₂ + t₃) = 0 := by rw [mul_add, mul_add, hpt₁, hpt₂, hpt₃]; simp
  have hwp : (t₁ + t₂ + t₃) * p = 0 := by rw [add_mul, add_mul, ht₁p, ht₂p, ht₃p]; simp
  have hpwsum : p + (t₁ + t₂ + t₃) = f := by rw [← hpsum]; abel
  have hfp : f * p = p := by rw [← hpwsum, add_mul, hwp, hp, add_zero]
  have hpf : p * f = p := by rw [← hpwsum, mul_add, hpw, hp, add_zero]
  -- `H = R ∙ p`
  have hgdidem : (g + d) * (g + d) = g + d := add_idem_of_ortho hg hd hgd hdg
  have hgdspan : (Ideal.span {g} : Ideal R) ⊔ Ideal.span {d} = Ideal.span {g + d} :=
    sup_span_of_ortho hg hd hgd hdg
  have hpgd : (Ideal.span {g + d} : Ideal R) = Ideal.span {p} := by rw [← hgdspan, hHp]
  obtain ⟨m, hm, _, hmw, hPm⟩ := exists_projected_idempotent
    hk hc hgdidem hp hw hkc hck
    (by simp only [mul_add, add_mul, hkg, hcg, hkd, hcd, add_zero])
    (by simp only [mul_add, add_mul, hgk, hdk, hgc, hdc, add_zero])
    (by rw [← hsum]; abel) hpwsum hpw hpgd
  -- the exchange
  obtain ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, ht₁q₁, hq₁t₁, ht₂q₂, hq₂t₂, ht₃q₃, hq₃t₃, hmqinf,
    hmqsup⟩ := exchange₃ H hw hm hmw ht₁ ht₂ ht₃ ht₁t₂ ht₂t₁ ht₁t₃ ht₃t₁ ht₂t₃ ht₃t₂ rfl
  have parts :=
    refined_summands hp ht₁ ht₂ ht₃ hpt₁ ht₁p hpt₂ ht₂p hpt₃ ht₃p
      ht₁t₂ ht₂t₁ ht₁t₃ ht₃t₁ ht₂t₃ ht₃t₂ hq₁ hq₂ hq₃ ht₁q₁ hq₁t₁ ht₂q₂ hq₂t₂ ht₃q₃ hq₃t₃
  have remaining := parts
  obtain ⟨hq₃', hq₃q₃', hq₃'q₃, hpq₃, hq₃p, hpq₃', hq₃'p, hq₁q₃', hq₃'q₁, hq₁'q₃, hq₃q₁', hq₂q₃',
    hq₃'q₂, hq₂'q₃, hq₃q₂', hA, hB, hAq₃, hq₃A, hpA, hAp, hAB, hBA, hpB, hBq₃', hq₃'B, hpAidem,
    hpAB, hBpA, hspanQ⟩ := remaining
  -- `R∙p ⊕ R∙m = R∙p ⊕ K`
  have hkf : k * f = k := by
    rw [← hsum]
    have h : k * (k + g + d + c) = k * k + k * g + k * d + k * c := by noncomm_ring
    rw [h, hk, hkg, hkd, hkc]; abel
  have hkspanm : (Ideal.span {k * (t₁ + t₂ + t₃)} : Ideal R) = Ideal.span {m} := by
    rw [← mulRight_span]; exact hPm
  have hkpw : k * p + k * (t₁ + t₂ + t₃) = k := by rw [← mul_add, hpwsum, hkf]
  have hmqspan : (Ideal.span {p} : Ideal R) ⊔ Ideal.span {m}
      = Ideal.span {p} ⊔ Ideal.span {k} := by
    rw [← hkspanm]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hval : k * (t₁ + t₂ + t₃) = k - k * p := eq_sub_of_add_eq' hkpw
      rw [hval]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self k))
        (Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨k, rfl⟩))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : k * p + k * (t₁ + t₂ + t₃) ∈
          (Ideal.span {p} : Ideal R) ⊔ Ideal.span {k * (t₁ + t₂ + t₃)} :=
        Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨k, rfl⟩))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      rwa [hkpw] at hmem
  -- the new four-fold decomposition
  have hpm_q : ((Ideal.span {p} : Ideal R) ⊔ Ideal.span {m}) ⊓ Ideal.span {q₁ + q₂ + q₃}
      = ⊥ := by
    refine inf_sup_bot_left ?_ hmqinf
    rw [hmqsup]
    exact inf_span_of_ortho hp hw hpw
  have hpm_qsup : ((Ideal.span {p} : Ideal R) ⊔ Ideal.span {m}) ⊔ Ideal.span {q₁ + q₂ + q₃}
      = Ideal.span {f} := by
    rw [sup_assoc, hmqsup, sup_span_of_ortho hp hw hpw hwp, hpwsum]
  have hpk_q : ((Ideal.span {p} : Ideal R) ⊔ Ideal.span {k}) ⊓ Ideal.span {q₁ + q₂ + q₃} = ⊥ := by
    rw [← hmqspan]; exact hpm_q
  have hpk_qsup : ((Ideal.span {p} : Ideal R) ⊔ Ideal.span {k}) ⊔ Ideal.span {q₁ + q₂ + q₃}
      = Ideal.span {f} := by rw [← hmqspan]; exact hpm_qsup
  have hkgd : k * (g + d) = 0 := by rw [mul_add, hkg, hkd]; simp
  have hkp_inf : (Ideal.span {k} : Ideal R) ⊓ Ideal.span {p} = ⊥ := by
    rw [← hpgd]; exact inf_span_of_ortho hk hgdidem hkgd
  have hKrest : (Ideal.span {k} : Ideal R) ⊓ (Ideal.span {p} ⊔ Ideal.span {q₁ + q₂ + q₃})
      = ⊥ := by
    refine inf_sup_bot_right ?_ hkp_inf
    rw [sup_comm (Ideal.span {k} : Ideal R) (Ideal.span {p})]; exact hpk_q
  have hKsup : (Ideal.span {k} : Ideal R) ⊔ (Ideal.span {p} ⊔ Ideal.span {q₁ + q₂ + q₃})
      = Ideal.span {f} := by
    rw [← sup_assoc, sup_comm (Ideal.span {k} : Ideal R) (Ideal.span {p})]; exact hpk_qsup
  have hpq_inf : (Ideal.span {p} : Ideal R) ⊓ Ideal.span {q₁ + q₂ + q₃} = ⊥ :=
    le_bot_iff.mp (hpk_q ▸ inf_le_inf_right _ le_sup_left)
  have h1 : (Ideal.span {k} : Ideal R) ⊓
      (Ideal.span {p} ⊔ ((Ideal.span {q₁ + q₂} : Ideal R) ⊔ Ideal.span {q₃})) = ⊥ := by
    rw [hspanQ]; exact hKrest
  have h1' : (Ideal.span {k} : Ideal R) ⊔
      (Ideal.span {p} ⊔ ((Ideal.span {q₁ + q₂} : Ideal R) ⊔ Ideal.span {q₃}))
      = Ideal.span {f} := by rw [hspanQ]; exact hKsup
  have h2 : (Ideal.span {p} : Ideal R) ⊓ ((Ideal.span {q₁ + q₂} : Ideal R) ⊔ Ideal.span {q₃})
      = ⊥ := by rw [hspanQ]; exact hpq_inf
  have h3 : (Ideal.span {q₁ + q₂} : Ideal R) ⊓ Ideal.span {q₃} = ⊥ :=
    inf_span_of_ortho hA hq₃ hAq₃
  obtain ⟨k₂, g₂, d₂, c₂, hk₂, hg₂, hd₂, hc₂, hk₂g₂, hg₂k₂, hk₂d₂, hd₂k₂, hk₂c₂, hc₂k₂,
    hg₂d₂, hd₂g₂, hg₂c₂, hc₂g₂, hd₂c₂, hc₂d₂, hsum₂, hK₂, hG₂, hD₂, hC₂⟩ :=
    exists_ortho_of_dec₄ hf h1 h1' h2 h3
  -- the data of the next stage
  have hmulg₂ : mulRight (Ideal.span {g₂} : Ideal R) a
      = mulRight (Ideal.span {g}) a ⊔ mulRight (Ideal.span {d}) a := by
    rw [← hG₂, ← hHp, mulRight_sup]
  have hpt₁idem : (p + t₁) * (p + t₁) = p + t₁ := add_idem_of_ortho hp ht₁ hpt₁ ht₁p
  have hpt₁t₂ : (p + t₁) * t₂ = 0 := by rw [add_mul, hpt₂, ht₁t₂]; simp
  have ht₂pt₁ : t₂ * (p + t₁) = 0 := by rw [mul_add, ht₂p, ht₂t₁]; simp
  have hLHS : (Ideal.span {f - b * a} : Ideal R) ⊔ mulRight (Ideal.span {g₂}) a
      = Ideal.span {p + t₁ + t₂} := by
    rw [hmulg₂, ← sup_assoc, hEsup, hHp, hD't₁, hDat₂,
      sup_span_of_ortho hp ht₁ hpt₁ ht₁p, sup_span_of_ortho hpt₁idem ht₂ hpt₁t₂ ht₂pt₁]
  have hRHS : (Ideal.span {g₂} : Ideal R) ⊔ Ideal.span {d₂} ⊔ Ideal.span {t₁ - q₁ + (t₂ - q₂)}
      = Ideal.span {p + t₁ + t₂} := by
    rw [← hG₂, ← hD₂, sup_span_of_ortho hp hA hpA hAp,
      sup_span_of_ortho hpAidem hB hpAB hBpA]
    have hval : p + (q₁ + q₂) + (t₁ - q₁ + (t₂ - q₂)) = p + t₁ + t₂ := by abel
    rw [hval]
  have hDD'sup₂ : (Ideal.span {d₂} : Ideal R) ⊔ Ideal.span {t₁ - q₁ + (t₂ - q₂)}
      = Ideal.span {t₁ + t₂} := by
    rw [← hD₂, sup_span_of_ortho hA hB hAB hBA]
    have hval : q₁ + q₂ + (t₁ - q₁ + (t₂ - q₂)) = t₁ + t₂ := by abel
    rw [hval]
  have hspang₂d₂ : (Ideal.span {g₂} : Ideal R) ⊔ Ideal.span {d₂} = Ideal.span {g₂ + d₂} :=
    sup_span_of_ortho hg₂ hd₂ hg₂d₂ hd₂g₂
  have hpAspan : (Ideal.span {g₂} : Ideal R) ⊔ Ideal.span {d₂} = Ideal.span {p + (q₁ + q₂)} := by
    rw [← hG₂, ← hD₂, sup_span_of_ortho hp hA hpA hAp]
  -- injectivity restricted to `D` and to `C`
  have hgdcidem : (g + d + c) * (g + d + c) = g + d + c := by
    have h1 : (g + d) * c = 0 := by rw [add_mul, hgc, hdc]; simp
    have h2 : c * (g + d) = 0 := by rw [mul_add, hcg, hcd]; simp
    exact add_idem_of_ortho hgdidem hc h1 h2
  have hdgdc : d * (g + d + c) = d := by
    rw [mul_add, mul_add, hdg, hd, hdc]; abel
  have hcgdc : c * (g + d + c) = c := by
    rw [mul_add, mul_add, hcg, hcd, hc]; abel
  have hinjd : ∀ z ∈ (Ideal.span {d} : Ideal R), z * a = 0 → z = 0 := fun z hz =>
    hinj z ((span_le_iff hgdcidem).mpr hdgdc hz)
  have hinjc : ∀ z ∈ (Ideal.span {c} : Ideal R), z * a = 0 → z = 0 := fun z hz =>
    hinj z ((span_le_iff hgdcidem).mpr hcgdc hz)
  -- `J4` for the next stage
  have hDt₂ : SEquiv (Ideal.span {d} : Ideal R) (Ideal.span {t₂}) :=
    sEquiv_mulRight hd ht₂ hinjd hDat₂
  have ht₂t₁idem : (t₂ + t₁) * (t₂ + t₁) = t₂ + t₁ := add_idem_of_ortho ht₂ ht₁ ht₂t₁ ht₁t₂
  have hD'refl : SEquiv D' (Ideal.span {t₁} : Ideal R) := by rw [hD't₁]; exact SEquiv.refl ht₁
  have hadd : SEquiv ((Ideal.span {d} : Ideal R) ⊔ D')
      ((Ideal.span {t₂} : Ideal R) ⊔ Ideal.span {t₁}) :=
    SEquiv.add hv ht₂t₁idem hDD'inf hDD'sup (inf_span_of_ortho ht₂ ht₁ ht₂t₁)
      (sup_span_of_ortho ht₂ ht₁ ht₂t₁ ht₁t₂) hDt₂ hD'refl
  have hJ4new : SEquiv (Ideal.span {f - b * a} : Ideal R) (Ideal.span {t₁ + t₂}) := by
    have hcomp := hJ4.trans hadd
    rwa [sup_span_of_ortho ht₂ ht₁ ht₂t₁ ht₁t₂, add_comm t₂ t₁] at hcomp
  -- `J5` for the next stage
  have hq₃t₃le : (Ideal.span {q₃} : Ideal R) ≤ Ideal.span {t₃} := (span_le_iff ht₃).mpr hq₃t₃
  have hc₂mem : c₂ ∈ (Ideal.span {c * a} : Ideal R) := by
    rw [← mulRight_span, hCat₃]
    exact hq₃t₃le (by rw [hC₂]; exact Ideal.mem_span_singleton_self c₂)
  obtain ⟨rr, hrr⟩ := Ideal.mem_span_singleton'.mp hc₂mem
  obtain ⟨zz, hzz⟩ := hJ5
  have hJ5new : ∃ z : R, c₂ = z * a ^ (n + 1) := by
    refine ⟨rr * zz, ?_⟩
    rw [← hrr, hzz, pow_succ]
    simp only [mul_assoc]
  have hFkspan : (Ideal.span {k₂} : Ideal R) = Ideal.span {f - a * b} := by
    rw [← hK₂]; exact hkspan
  have hFEinf : (Ideal.span {f - b * a} : Ideal R) ⊓ mulRight (Ideal.span {g₂}) a = ⊥ := by
    rw [hmulg₂]; exact hEGaDa
  have hFHD' : (Ideal.span {g₂ + d₂} : Ideal R) ⊓ Ideal.span {t₁ - q₁ + (t₂ - q₂)} = ⊥ := by
    rw [← hspang₂d₂, hpAspan]
    exact inf_span_of_ortho hpAidem hB hpAB
  have hFDD'inf : (Ideal.span {d₂} : Ideal R) ⊓ Ideal.span {t₁ - q₁ + (t₂ - q₂)} = ⊥ := by
    rw [← hD₂]; exact inf_span_of_ortho hA hB hAB
  have hFJ4 : SEquiv (Ideal.span {f - b * a} : Ideal R)
      (Ideal.span {d₂} ⊔ Ideal.span {t₁ - q₁ + (t₂ - q₂)}) := by
    rw [hDD'sup₂]; exact hJ4new
  refine ⟨Stage.mk k₂ g₂ d₂ c₂ (Ideal.span {t₁ - q₁ + (t₂ - q₂)}) (t₁ + t₂)
    hk₂ hg₂ hd₂ hc₂ hk₂g₂ hg₂k₂ hk₂d₂ hd₂k₂ hk₂c₂ hc₂k₂ hg₂d₂ hd₂g₂ hg₂c₂ hc₂g₂ hd₂c₂ hc₂d₂
    hsum₂ hFkspan hFEinf (hLHS.trans hRHS.symm) hFHD' ht₁₂ hFDD'inf hDD'sup₂ hFJ4 hJ5new,
    Ideal.span {t₃ - q₃}, ?_, ?_, ?_, ?_, ?_⟩
  -- the links used by Theorem 2
  · exact last_summands_equiv hf hk hg hd hc hkg hgk hkd hdk hkc hck hgd hdg hgc hcg hdc hcd
      hsum hgdidem hkgd hpgd hk₂ hg₂ hd₂ hc₂ hk₂g₂ hg₂k₂ hk₂d₂ hd₂k₂ hk₂c₂ hc₂k₂
      hg₂d₂ hd₂g₂ hg₂c₂ hc₂g₂ hd₂c₂ hc₂d₂ hsum₂ hK₂ hG₂
  · -- `C ≅ C₂ ⊕ C'`
    have hspanC : (Ideal.span {c₂} : Ideal R) ⊔ Ideal.span {t₃ - q₃} = Ideal.span {t₃} := by
      rw [← hC₂, sup_span_of_ortho hq₃ hq₃' hq₃q₃' hq₃'q₃]
      have hval : q₃ + (t₃ - q₃) = t₃ := by abel
      rw [hval]
    rw [hspanC]
    exact sEquiv_mulRight hc ht₃ hinjc hCat₃
  · exact kernel_remainder_equiv hf hk₂ hg₂ hd₂ hc₂ hk₂g₂ hg₂k₂ hk₂d₂ hd₂k₂ hk₂c₂ hc₂k₂
      hg₂d₂ hd₂g₂ hg₂c₂ hc₂g₂ hd₂c₂ hc₂d₂ hsum₂ hpsum hq₃ parts hspang₂d₂ hpAspan hC₂ hFkspan
  · exact inf_span_of_ortho hB hq₃' hBq₃'
  · exact ⟨t₁ - q₁ + (t₂ - q₂) + (t₃ - q₃), add_idem_of_ortho hB hq₃' hBq₃' hq₃'B,
      sup_span_of_ortho hB hq₃' hBq₃' hq₃'B⟩



/-- Every stage of the ladder exists. -/
theorem exists_stage (H : ∀ x : R, ∃ (m : ℕ) (y : R), 0 < m ∧ x ^ m = x ^ (m + 1) * y)
    (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbf : b * f = b) (haba : a * b * a = a) (hbab : b * a * b = b) :
    ∀ n : ℕ, Nonempty (Stage f a b (n + 1)) := by
  intro n
  induction n with
  | zero => exact base H hf hfa haf hfb hbf haba hbab
  | succ m ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨T, _⟩ := step H hf hfa haf hfb hbf haba hbab S
    exact ⟨T⟩

theorem SEquiv.toIEquiv {e e' : R} (he : e * e = e) (he' : e' * e' = e')
    (h : SEquiv (Ideal.span {e} : Ideal R) (Ideal.span {e'})) : IEquiv e e' := by
  obtain ⟨x, y, hxy, hX, hY⟩ := h
  exact ((IEquiv.of_span_eq he hxy.left_idem hX).trans hxy).trans
    (IEquiv.of_span_eq hxy.right_idem he' hY.symm)

/-- **Ara's Theorem 2**, in the corner `fRf` and in the form `κ ≈ ε`: for a regular nilpotent
`a` of `fRf` with inner inverse `b`, the idempotents `f - a b` (the annihilator) and `f - b a`
(the cokernel) are equivalent.  This is precisely the statement that `a` is unit-regular in
`fRf`. -/
theorem ieq_of_nilpotent (H : ∀ x : R, ∃ (m : ℕ) (y : R), 0 < m ∧ x ^ m = x ^ (m + 1) * y)
    (hf : f * f = f) (hfa : f * a = a) (haf : a * f = a)
    (hfb : f * b = b) (hbf : b * f = b) (haba : a * b * a = a) (hbab : b * a * b = b)
    {N : ℕ} (hnil : a ^ N = 0) : IEquiv (f - a * b) (f - b * a) := by
  obtain ⟨hab, hba, hκ, hε, _, _, _, _⟩ := corner_facts hf hfa haf hfb hbf haba hbab
  obtain ⟨S⟩ := exists_stage H hf hfa haf hfb hbf haba hbab N
  obtain ⟨T, C', hL1, hL2, hL3, hL4inf, u, hu, hL4sup⟩ :=
    step H hf hfa haf hfb hbf haba hbab S
  -- the ladder terminates: `C_{N+2} = 0`
  have hazero : a ^ (N + 1 + 1) = 0 := by
    have : a ^ (N + 1 + 1) = a ^ N * a ^ 2 := by rw [← pow_add]
    rw [this, hnil, zero_mul]
  obtain ⟨z, hz⟩ := T.hJ5
  have hTc : T.c = 0 := by rw [hz, hazero, mul_zero]
  have hTcspan : (Ideal.span {T.c} : Ideal R) = ⊥ := by rw [hTc]; simp
  -- `C' ≅ D₂`
  have hL1' : SEquiv (Ideal.span {S.c} : Ideal R) (Ideal.span {T.d}) := by
    rwa [hTcspan, sup_bot_eq] at hL1
  have hL2' : SEquiv (Ideal.span {S.c} : Ideal R) C' := by
    rwa [hTcspan, bot_sup_eq] at hL2
  have hC'D : SEquiv C' (Ideal.span {T.d} : Ideal R) := hL2'.symm.trans hL1'
  -- additivity
  have hD'inf' : T.D' ⊓ (Ideal.span {T.d} : Ideal R) = ⊥ := by
    rw [inf_comm]; exact T.hDD'inf
  have hD'sup' : T.D' ⊔ (Ideal.span {T.d} : Ideal R) = Ideal.span {T.v} := by
    rw [sup_comm]; exact T.hDD'sup
  have hD'gen : ∃ x : R, x * x = x ∧ T.D' = Ideal.span {x} := by
    obtain ⟨x, hx, _, _, hX⟩ := exists_idem_of_summand T.hv hD'inf' hD'sup'
    exact ⟨x, hx, hX⟩
  obtain ⟨x₀, hx₀, hD'x₀⟩ := hD'gen
  have hD'refl : SEquiv T.D' T.D' := by rw [hD'x₀]; exact SEquiv.refl hx₀
  have hadd : SEquiv (T.D' ⊔ C') (T.D' ⊔ Ideal.span {T.d}) := by
    exact SEquiv.add hu T.hv hL4inf hL4sup hD'inf' hD'sup' hD'refl hC'D
  have hfinal : SEquiv (Ideal.span {f - a * b} : Ideal R) (Ideal.span {f - b * a}) := by
    refine (hL3.trans hadd).trans ?_
    rw [sup_comm]
    exact T.hJ4.symm
  exact SEquiv.toIEquiv hκ hε hfinal

end Ladder

/-! ## Ara's Theorem 2, in the form `T123` needs it -/

/-- **Ara's Theorem 2** [Proc. AMS **124** (1996), Theorem 2] for strongly π-regular rings:
*every regular nilpotent element of every corner `fRf` is unit-regular in that corner.*

This is the residual hypothesis `AraStableRange.NilpotentRegularCornerUnitRegular` of
`DartLean.Slop.Regular.AraStableRange`, and with it `T123` (`strongly π-regular ⟹ stable range 1`)
is complete. -/
theorem nilpotentRegularCornerUnitRegular {R : Type u} [Ring R]
    (H : ∀ x : R, ∃ (m : ℕ) (y : R), 0 < m ∧ x ^ m = x ^ (m + 1) * y) :
    AraStableRange.NilpotentRegularCornerUnitRegular R := by
  intro f A B hf hfAf hnil hfBf hABA
  have hfA : f * A = A := by
    conv_lhs => rw [← hfAf]
    calc f * (f * A * f) = (f * f) * A * f := by simp only [mul_assoc]
      _ = A := by rw [hf, hfAf]
  have hAf : A * f = A := by
    conv_lhs => rw [← hfAf]
    calc f * A * f * f = f * A * (f * f) := by simp only [mul_assoc]
      _ = A := by rw [hf, hfAf]
  have hfB : f * B = B := by
    conv_lhs => rw [← hfBf]
    calc f * (f * B * f) = (f * f) * B * f := by simp only [mul_assoc]
      _ = B := by rw [hf, hfBf]
  have hBf : B * f = B := by
    conv_lhs => rw [← hfBf]
    calc f * B * f * f = f * B * (f * f) := by simp only [mul_assoc]
      _ = B := by rw [hf, hfBf]
  -- normalise the inner inverse
  have hfB' : f * (B * A * B) = B * A * B := by rw [← mul_assoc, ← mul_assoc, hfB]
  have hB'f : (B * A * B) * f = B * A * B := by rw [mul_assoc, mul_assoc, hBf, ← mul_assoc]
  have hAB'A : A * (B * A * B) * A = A := by
    calc A * (B * A * B) * A = (A * B * A) * (B * A) := by simp only [mul_assoc]
      _ = A * (B * A) := by rw [hABA]
      _ = A := by rw [← mul_assoc]; exact hABA
  have hB'AB' : (B * A * B) * A * (B * A * B) = B * A * B := by
    calc (B * A * B) * A * (B * A * B) = B * (A * B * A) * (B * A * B) := by
          simp only [mul_assoc]
      _ = B * A * (B * A * B) := by rw [hABA]
      _ = B * (A * B * A) * B := by simp only [mul_assoc]
      _ = B * A * B := by rw [hABA]
  obtain ⟨N, hN⟩ := hnil
  obtain ⟨hκ, hε, x, y, hxy, hyx, hx, hy⟩ :=
    ieq_of_nilpotent H hf hfA hAf hfB' hB'f hAB'A hB'AB' hN
  -- the corner identities for `κ = f - A B'` and `ε = f - B' A`
  have hfκ : f * (f - A * (B * A * B)) = f - A * (B * A * B) := by
    have h : f * (f - A * (B * A * B)) = f * f - (f * A) * (B * A * B) := by
      simp only [mul_sub, mul_assoc]
    rw [h, hf, hfA]
  have hκf : (f - A * (B * A * B)) * f = f - A * (B * A * B) := by
    have h : (f - A * (B * A * B)) * f = f * f - A * ((B * A * B) * f) := by
      simp only [sub_mul, mul_assoc]
    rw [h, hf, hB'f]
  have hfε : f * (f - B * A * B * A) = f - B * A * B * A := by
    have h : f * (f - B * A * B * A) = f * f - (f * (B * A * B)) * A := by
      simp only [mul_sub, mul_assoc]
    rw [h, hf, hfB']
  have hεf : (f - B * A * B * A) * f = f - B * A * B * A := by
    have h : (f - B * A * B * A) * f = f * f - (B * A * B) * (A * f) := by
      simp only [sub_mul, mul_assoc]
    rw [h, hf, hAf]
  have hAε : A * (f - B * A * B * A) = 0 := by
    have h : A * (f - B * A * B * A) = A * f - (A * (B * A * B)) * A := by
      simp only [mul_sub, mul_assoc]
    rw [h, hAf, hAB'A, sub_self]
  have hκA : (f - A * (B * A * B)) * A = 0 := by
    have h : (f - A * (B * A * B)) * A = f * A - A * (B * A * B) * A := by
      simp only [sub_mul]
    rw [h, hfA, hAB'A, sub_self]
  have hεB' : (f - B * A * B * A) * (B * A * B) = 0 := by
    have h : (f - B * A * B * A) * (B * A * B) = f * (B * A * B) - (B * A * B) * A * (B * A * B)
      := by simp only [sub_mul, mul_assoc]
    rw [h, hfB', hB'AB', sub_self]
  have hB'κ : (B * A * B) * (f - A * (B * A * B)) = 0 := by
    have h : (B * A * B) * (f - A * (B * A * B))
        = (B * A * B) * f - (B * A * B) * A * (B * A * B) := by simp only [mul_sub, mul_assoc]
    rw [h, hB'f, hB'AB', sub_self]
  -- normalisations of the equivalence witnesses
  have hκx : (f - A * (B * A * B)) * x = x := norm_left hκ hx
  have hxε : x * (f - B * A * B * A) = x := norm_right hε hx
  have hεy : (f - B * A * B * A) * y = y := norm_left hε hy
  have hyκ : y * (f - A * (B * A * B)) = y := norm_right hκ hy
  have hAy : A * y = 0 := by
    conv_lhs => rw [← hεy]
    rw [← mul_assoc, hAε, zero_mul]
  have hyA : y * A = 0 := by
    conv_lhs => rw [← hyκ]
    rw [mul_assoc, hκA, mul_zero]
  have hxB' : x * (B * A * B) = 0 := by
    conv_lhs => rw [← hxε]
    rw [mul_assoc, hεB', mul_zero]
  have hB'x : (B * A * B) * x = 0 := by
    conv_lhs => rw [← hκx]
    rw [← mul_assoc, hB'κ, zero_mul]
  have hfx : f * x = x := by
    conv_lhs => rw [← hκx]
    rw [← mul_assoc, hfκ, hκx]
  have hxf : x * f = x := by
    conv_lhs => rw [← hxε]
    rw [mul_assoc, hεf, hxε]
  have hfy : f * y = y := by
    conv_lhs => rw [← hεy]
    rw [← mul_assoc, hfε, hεy]
  have hyf : y * f = y := by
    conv_lhs => rw [← hyκ]
    rw [mul_assoc, hκf, hyκ]
  -- the corner unit
  have hUV : (B * A * B + y) * (A + x) = f := by
    have e : (B * A * B + y) * (A + x)
        = (B * A * B) * A + (B * A * B) * x + (y * A + y * x) := by noncomm_ring
    rw [e, hB'x, hyA, hyx]; abel
  have hVU : (A + x) * (B * A * B + y) = f := by
    have e : (A + x) * (B * A * B + y)
        = A * (B * A * B) + A * y + (x * (B * A * B) + x * y) := by noncomm_ring
    rw [e, hxB', hAy, hxy]; abel
  have hfUf : f * (B * A * B + y) * f = B * A * B + y := by
    have e : f * (B * A * B + y) * f = (f * (B * A * B)) * f + (f * y) * f := by
      simp only [mul_add, add_mul]
    rw [e, hfB', hB'f, hfy, hyf]
  have hUf : (B * A * B + y) * f = B * A * B + y := by rw [add_mul, hB'f, hyf]
  have hfU : f * (B * A * B + y) = B * A * B + y := by rw [mul_add, hfB', hfy]
  have hfV : f * (A + x) = A + x := by rw [mul_add, hfA, hfx]
  have hVf : (A + x) * f = A + x := by rw [add_mul, hAf, hxf]
  refine ⟨B * A * B + y, hfUf, ?_, ?_⟩
  · have h1 : ((B * A * B + y) + (1 - f)) * ((A + x) + (1 - f)) = 1 := by
      have e : ((B * A * B + y) + (1 - f)) * ((A + x) + (1 - f))
          = (B * A * B + y) * (A + x) + ((B * A * B + y) - (B * A * B + y) * f)
            + ((A + x) - f * (A + x)) + (1 - f - f + f * f) := by noncomm_ring
      rw [e, hUV, hUf, hfV, hf]; abel
    have h2 : ((A + x) + (1 - f)) * ((B * A * B + y) + (1 - f)) = 1 := by
      have e : ((A + x) + (1 - f)) * ((B * A * B + y) + (1 - f))
          = (A + x) * (B * A * B + y) + ((A + x) - (A + x) * f)
            + ((B * A * B + y) - f * (B * A * B + y)) + (1 - f - f + f * f) := by noncomm_ring
      rw [e, hVU, hVf, hfU, hf]; abel
    exact ⟨⟨(B * A * B + y) + (1 - f), (A + x) + (1 - f), h1, h2⟩, rfl⟩
  · have e : A * (B * A * B + y) * A = A * (B * A * B) * A + (A * y) * A := by noncomm_ring
    rw [e, hAy, hAB'A]; simp

end AraLemma1

end DartLean
