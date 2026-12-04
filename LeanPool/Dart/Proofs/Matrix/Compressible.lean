/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P144.Def
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Center

/-! # Compressible rings

General facts about DART's `PROP_000144` ("compressible": `Z(eRe) = e Z(R) e` for every
idempotent `e`), following Berberian, *Baer rings and Baer\*-rings* (1988 revision), §3.

The main content is:

* `centerCorner_subset_cornerCenter` — the inclusion `e Z(R) e ⊆ Z(eRe)`, valid in every ring;
* `cornerCenter_eq_centerCorner_of_mem_center` — **Berberian 3.25**: a *central* idempotent `u`
  has `Z(uRu) = u Z(R) u`;
* `P144_of_central_split` — the bookkeeping half of **Berberian 3.27**: if a central idempotent
  `u` splits `R` into a part `uR` all of whose idempotents are central and a part `(1-u)R` which
  is compressible, then `R` is compressible.

`cornerCenter` and `centerCorner` are defined in `DartLean/Slop/RingProperties/P144/Def.lean`.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- `e Z(R) e ⊆ Z(eRe)` in **any** ring: a central element stays central after compression.
No hypothesis on `e` beyond idempotence is needed. -/
theorem centerCorner_subset_cornerCenter {e : R} (he : IsIdempotentElem e) :
    centerCorner e ⊆ cornerCenter e := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Semigroup.mem_center_iff] at hz
  refine ⟨⟨z, rfl⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hee : e * e = e := he.eq
  have hee2 : ∀ x : R, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hzr : ∀ x y : R, x * (z * y) = z * (x * y) := fun x y => by
    rw [← mul_assoc, hz x, mul_assoc]
  simp only [mul_assoc, hzr, hee, hee2]

/-- **Berberian 3.25** (*Baer rings and Baer\*-rings*, p. 19): if `u` is a *central* idempotent of
`R`, then the corner `uRu = uR` has center `uZ(R)`; i.e. `Z(uRu) = u Z(R) u`.

Berberian's one-line proof is `A = uA × (1-u)A`; the direct argument below avoids setting up that
decomposition. The point is that an element `x = u r u` of the corner which centralizes the corner
automatically centralizes all of `R`: for `g : R` one has `x * g = x * (u * g)` (since `x * u = x`)
and `u * g` lies in the corner (since `u` is central), so `x * (u * g) = (u * g) * x = g * (u * x)
= g * x`. Hence `x` is itself central and `x = u * x * u`. -/
theorem cornerCenter_eq_centerCorner_of_mem_center {u : R} (hu : IsIdempotentElem u)
    (huc : u ∈ Set.center R) : cornerCenter u = centerCorner u := by
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hu)
  rw [Semigroup.mem_center_iff] at huc
  have huu : u * u = u := hu.eq
  rintro _ ⟨⟨r, rfl⟩, hcomm⟩
  have hux : u * (u * r * u) = u * r * u := by rw [← mul_assoc, ← mul_assoc, huu]
  have hxu : u * r * u * u = u * r * u := by rw [mul_assoc, huu]
  have hmem : ∀ g : R, u * g ∈ Set.range (fun r : R => u * r * u) := fun g =>
    ⟨g, by
      change u * g * u = u * g
      rw [mul_assoc, huc g, ← mul_assoc, huu]⟩
  have h1 : ∀ g : R, u * r * u * (u * g) = u * g * (u * r * u) := fun g => hcomm _ (hmem g)
  have hcen : u * r * u ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro g
    calc g * (u * r * u) = g * (u * (u * r * u)) := by rw [hux]
      _ = g * u * (u * r * u) := (mul_assoc g u (u * r * u)).symm
      _ = u * g * (u * r * u) := by rw [huc g]
      _ = u * r * u * (u * g) := (h1 g).symm
      _ = u * r * u * u * g := (mul_assoc (u * r * u) u g).symm
      _ = u * r * u * g := by rw [hxu]
  exact ⟨u * r * u, hcen, by simp only [hux, hxu]⟩

section CentralSplit

variable {u e : R}

/-- For a central idempotent `u` and any `e`, compression to the corner `(ue)R(ue)` is just
`u` times compression to `eRe`. -/
theorem corner_mul_central (hu : IsIdempotentElem u) (huc : u ∈ Set.center R) (e s : R) :
    u * e * s * (u * e) = u * (e * s * e) := by
  have hz := Semigroup.mem_center_iff.mp huc
  have h1 : s * u = u * s := hz s
  have h2 : e * u = u * e := hz e
  have huu : u * u = u := hu.eq
  calc u * e * s * (u * e) = u * e * (s * u) * e := by simp only [mul_assoc]
    _ = u * e * (u * s) * e := by rw [h1]
    _ = u * (e * u) * s * e := by simp only [mul_assoc]
    _ = u * (u * e) * s * e := by rw [h2]
    _ = u * u * (e * s * e) := by simp only [mul_assoc]
    _ = u * (e * s * e) := by rw [huu]

/-- `u * e` is idempotent whenever `u` is a central idempotent and `e` is idempotent. -/
theorem isIdempotentElem_mul_of_mem_center (hu : IsIdempotentElem u) (huc : u ∈ Set.center R)
    (he : IsIdempotentElem e) : IsIdempotentElem (u * e) := by
  have hz := Semigroup.mem_center_iff.mp huc
  change u * e * (u * e) = u * e
  calc u * e * (u * e) = u * (e * u) * e := by simp only [mul_assoc]
    _ = u * (u * e) * e := by rw [hz e]
    _ = u * u * (e * e) := by simp only [mul_assoc]
    _ = u * e := by rw [hu.eq, he.eq]

/-- Compressing a central element of `Z(eRe)` by a central idempotent `u` lands in `Z((ue)R(ue))`.
This is the step that lets Berberian 3.27 treat the two factors of `R = uR × (1-u)R` separately. -/
theorem mul_mem_cornerCenter (hu : IsIdempotentElem u) (huc : u ∈ Set.center R) {x : R}
    (hx : x ∈ cornerCenter e) : u * x ∈ cornerCenter (u * e) := by
  obtain ⟨⟨r, rfl⟩, hcomm⟩ := hx
  have hz := Semigroup.mem_center_iff.mp huc
  have huu : u * u = u := hu.eq
  have hmul : ∀ p q : R, u * p * (u * q) = u * (p * q) := by
    intro p q
    calc u * p * (u * q) = u * (p * u) * q := by simp only [mul_assoc]
      _ = u * (u * p) * q := by rw [hz p]
      _ = u * u * (p * q) := by simp only [mul_assoc]
      _ = u * (p * q) := by rw [huu]
  refine ⟨⟨r, corner_mul_central hu huc e r⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hab : (e * r * e) * (e * s * e) = (e * s * e) * (e * r * e) := hcomm _ ⟨s, rfl⟩
  dsimp only
  rw [corner_mul_central hu huc e s, hmul, hmul, hab]

/-- **The bookkeeping half of Berberian 3.27** (*Baer rings and Baer\*-rings*, pp. 19–20).

Suppose a central idempotent `u` splits `R` as `uR × (1-u)R`, where

* every idempotent of the `uR` factor is central in `R` (`hab`: `uR` is *abelian*), and
* the `(1-u)R` factor is compressible (`hcomp`, stated for idempotents `e` of `R` lying under
  `1 - u`; note `Z((1-u)R(1-u)) = (1-u)Z(R)` by `cornerCenter_eq_centerCorner_of_mem_center`, so
  compressibility of the corner ring `(1-u)R(1-u)` is exactly `cornerCenter e = centerCorner e`
  for such `e`).

Then `R` is compressible.

**Proof.** Given an idempotent `e`, write `e = ue + (1-u)e`, an orthogonal sum of idempotents
lying under `u` and under `1 - u`.  If `x ∈ Z(eRe)`, then `ux ∈ Z((ue)R(ue))` and
`(1-u)x ∈ Z(((1-u)e)R((1-u)e))` (`mul_mem_cornerCenter`).  The first corner has a *central*
idempotent as its identity, so Berberian 3.25 gives `ux = (ue)z₁(ue) = u(e z₁ e)`; the second is
handled by `hcomp`, giving `(1-u)x = (1-u)(e z₂ e)`.  Adding, `x = e (u z₁ + (1-u) z₂) e` with
`u z₁ + (1-u) z₂` central. -/
theorem P144_of_central_split (hu : IsIdempotentElem u) (huc : u ∈ Set.center R)
    (hab : ∀ f : R, IsIdempotentElem f → f * u = f → f ∈ Set.center R)
    (hcomp : ∀ f : R, IsIdempotentElem f → f * (1 - u) = f → cornerCenter f = centerCorner f) :
    P144 R := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  intro x hx
  have hz := Semigroup.mem_center_iff.mp huc
  have huu : u * u = u := hu.eq
  set v : R := 1 - u with hv
  have hvu : IsIdempotentElem v := IsIdempotentElem.one_sub hu
  have hvc : v ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro g
    simp only [hv, sub_mul, mul_sub, one_mul, mul_one, hz g]
  have hzv := Semigroup.mem_center_iff.mp hvc
  -- the two halves of `e`
  have hue : IsIdempotentElem (u * e) := isIdempotentElem_mul_of_mem_center hu huc he
  have hve : IsIdempotentElem (v * e) := isIdempotentElem_mul_of_mem_center hvu hvc he
  have hueu : u * e * u = u * e := by
    calc u * e * u = u * (e * u) := mul_assoc ..
      _ = u * (u * e) := by rw [hz e]
      _ = u * u * e := (mul_assoc ..).symm
      _ = u * e := by rw [huu]
  have hvev : v * e * v = v * e := by
    calc v * e * v = v * (e * v) := mul_assoc ..
      _ = v * (v * e) := by rw [hzv e]
      _ = v * v * e := (mul_assoc ..).symm
      _ = v * e := by rw [hvu.eq]
  -- the `u` half is a *central* idempotent by `hab`, so Berberian 3.25 applies
  have huec : u * e ∈ Set.center R := hab _ hue hueu
  have h1 : u * x ∈ centerCorner (u * e) := by
    rw [← cornerCenter_eq_centerCorner_of_mem_center hue huec]
    exact mul_mem_cornerCenter hu huc hx
  have h2 : v * x ∈ centerCorner (v * e) := by
    rw [← hcomp _ hve hvev]
    exact mul_mem_cornerCenter hvu hvc hx
  obtain ⟨z₁, hz₁, he₁⟩ := h1
  obtain ⟨z₂, hz₂, he₂⟩ := h2
  have he₁' : u * e * z₁ * (u * e) = u * x := he₁
  have he₂' : v * e * z₂ * (v * e) = v * x := he₂
  have hpull : ∀ w z : R, w ∈ Set.center R → e * (w * z) * e = w * (e * z * e) := by
    intro w z hw
    have hwz := Semigroup.mem_center_iff.mp hw
    calc e * (w * z) * e = e * w * z * e := by simp only [mul_assoc]
      _ = w * e * z * e := by rw [hwz e]
      _ = w * (e * z * e) := by simp only [mul_assoc]
  refine ⟨u * z₁ + v * z₂, Set.add_mem_center (Set.mul_mem_center huc hz₁)
    (Set.mul_mem_center hvc hz₂), ?_⟩
  have e₁ : u * x = u * (e * z₁ * e) := by
    rw [← he₁', corner_mul_central hu huc e z₁]
  have e₂ : v * x = v * (e * z₂ * e) := by
    rw [← he₂', corner_mul_central hvu hvc e z₂]
  have huv : u + v = 1 := by rw [hv]; simp
  have hsplit : u * x + v * x = x := by rw [← add_mul, huv, one_mul]
  change e * (u * z₁ + v * z₂) * e = x
  calc e * (u * z₁ + v * z₂) * e = e * (u * z₁) * e + e * (v * z₂) * e := by
        rw [mul_add, add_mul]
    _ = u * (e * z₁ * e) + v * (e * z₂ * e) := by rw [hpull u z₁ huc, hpull v z₂ hvc]
    _ = u * x + v * x := by rw [e₁, e₂]
    _ = x := hsplit

end CentralSplit

end DartLean
