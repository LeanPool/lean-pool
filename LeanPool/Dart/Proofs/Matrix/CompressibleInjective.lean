/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.CentralCover
public import LeanPool.Dart.Proofs.Matrix.Compressible
public import LeanPool.Dart.Proofs.Radicals.SimpleRing

/-! # Compressibility of a corner: the extension argument

This file proves the *analytic* half of Berberian 3.27 — namely Berberian 3.26, i.e. L. Jérémy
[15, Lemma 0.2] — in the form actually needed by DART's `LOG_000369`, and **without** Baer-ring
central covers of projections, without the double centralizer theorem and without the maximal
quotient ring.

Everything rests on one construction.  Let `f` be an idempotent of a semiprime ring `R` and let
`x ∈ Z(fRf)`.  The two-sided ideal `J = RfR` (`twoSidedIdealOf f`, presented as the range of
`Finsupp.linearCombination R (fun p : R × R => p.1 * f * p.2)`, so no `TwoSidedIdeal.span` is
needed) carries a well-defined `R`-`R`-bimodule map

`φ : J → R`, `φ (∑ aᵢ f bᵢ) = ∑ aᵢ x bᵢ`.

Well-definedness is a semiprimeness argument: if `∑ aᵢ f bᵢ = 0` then, for `c = ∑ aᵢ x bᵢ`,
`f p c q f = (f p (∑ aᵢ f bᵢ) q f) x = 0` for all `p, q` (using `x = f x f` and that `x` commutes
with `fRf`), whence `c (a f b) = 0` for all `a, b`, and `c = 0` because `f` is *faithful*.  If `φ`
is right multiplication by some `z ∈ R`, bimodularity of `φ` forces `z` to be **central**, and
`x = φ f = f z = f z f ∈ f Z(R) f`.

Three theorems come out of this, differing only in how `φ` is realized:

* `cornerCenter_eq_centerCorner_of_extension` — the core, with the realization of `φ` as a
  hypothesis;
* `cornerCenter_eq_centerCorner_of_isInjectiveCorner` — **Berberian 3.26**: `φ` is realized
  because a central idempotent `w ≥ f` has `Rw` injective (`IsInjectiveCorner w`, Baer's criterion
  relativized to `w`); central covers (`DartLean/Slop/Annihilators/CentralCover.lean`) supply
    faithfulness;
* `cornerCenter_eq_centerCorner_of_isFull` — the **Morita** case: if `f` is a *full* idempotent
  (`1 = ∑ᵢ aᵢ f bᵢ`) then `J = R` and `φ` is realized by `z = φ 1`, with no hypothesis beyond
  semiprimeness.  Consequence: **every simple ring is compressible** (`p144_of_isSimpleRing`), a
  fact DART does not record.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **Baer's criterion relativized to a central idempotent `w`**: every `R`-linear map from a left
ideal contained in `Rw` into `R` is right multiplication by a ring element.  For `w = 1` this is
exactly left self-injectivity of `R` (`isInjectiveCorner_one`); in general it says that the left
`R`-module `Rw` — that is, the ring direct factor `wR` — is injective. -/
def IsInjectiveCorner (w : R) : Prop :=
  ∀ J : Ideal R, (∀ y ∈ J, y * w = y) → ∀ φ : J →ₗ[R] R,
    ∃ z : R, ∀ (y : R) (hy : y ∈ J), φ ⟨y, hy⟩ = y * z

/-- A left self-injective ring satisfies `IsInjectiveCorner 1`. -/
theorem isInjectiveCorner_one (inj : Module.Injective R R) : IsInjectiveCorner (1 : R) :=
  fun J _ φ => exists_forall_eq_mul_of_injective inj J φ

/-! ### Two elementary lemmas -/

/-- Compression to a corner is idempotent: `f (f r f) f = f r f`. -/
theorem corner_eq_self {f : R} (hf : IsIdempotentElem f) (r : R) :
    f * (f * r * f) * f = f * r * f := by
  calc f * (f * r * f) * f = f * f * r * (f * f) := by noncomm_ring
    _ = f * r * f := by rw [hf.eq]

section Finsupp

variable {ι : Type u} (v : ι → R)

/-- Right multiplication commutes with `linearCombination` by twisting the family. -/
theorem linearCombination_mul (t : ι →₀ R) (r : R) :
    Finsupp.linearCombination R v t * r = Finsupp.linearCombination R (fun b => v b * r) t := by
  refine Finsupp.induction_linear t ?_ ?_ ?_
  · simp
  · intro t₁ t₂ h₁ h₂; simp [add_mul, h₁, h₂]
  · intro a b; simp [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc]

/-- If every generator is fixed by right multiplication by `w`, so is every combination. -/
theorem linearCombination_mul_eq_self {w : R} (h : ∀ b, v b * w = v b) (t : ι →₀ R) :
    Finsupp.linearCombination R v t * w = Finsupp.linearCombination R v t := by
  have hv : (fun b => v b * w) = v := funext h
  rw [linearCombination_mul, hv]

end Finsupp

/-! ### The two-sided ideal `R f R` as a left ideal -/

/-- The two-sided ideal `R f R`, viewed as a *left* ideal: the range of the linear map
`(R × R →₀ R) → R` sending the generator indexed by `(a, b)` to `a * f * b`.  Presenting it this
way (rather than as a `TwoSidedIdeal.span`) is what makes the bimodule map `φ` of this file
constructible: a map out of `R f R` is a map out of a range, hence a map out of a quotient of a
free module. -/
@[reducible] noncomputable def twoSidedIdealOf (f : R) : Ideal R :=
  LinearMap.range (Finsupp.linearCombination R (fun p : R × R => p.1 * f * p.2))

theorem mem_twoSidedIdealOf (f a b : R) : a * f * b ∈ twoSidedIdealOf f :=
  ⟨Finsupp.single (a, b) 1, by simp [Finsupp.linearCombination_single, smul_eq_mul]⟩

/-- If `f` lies under the central idempotent `u`, so does all of `R f R`. -/
theorem mul_eq_self_of_mem_twoSidedIdealOf {f u : R} (huc : u ∈ Set.center R) (huf : f * u = f)
    {y : R} (hy : y ∈ twoSidedIdealOf f) : y * u = y := by
  obtain ⟨t, rfl⟩ := hy
  refine linearCombination_mul_eq_self _ (fun p => ?_) t
  have hucomm := Semigroup.mem_center_iff.mp huc
  calc p.1 * f * p.2 * u = p.1 * f * (u * p.2) := by rw [mul_assoc, hucomm p.2]
    _ = p.1 * (f * u) * p.2 := by noncomm_ring
    _ = p.1 * f * p.2 := by rw [huf]

/-- A **full** idempotent generates everything: if `1 = ∑ᵢ aᵢ f bᵢ` then `R f R = R`. -/
theorem twoSidedIdealOf_eq_top {f : R} {n : ℕ} {a b : Fin n → R}
    (h : ∑ i, a i * f * b i = 1) : twoSidedIdealOf f = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine ⟨∑ i, Finsupp.single (a i, b i) (1 : R), ?_⟩
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  exact h

/-! ### The core extension argument -/

/-- **The core of Berberian 3.26.**  Let `R` be semiprime, `f` an idempotent lying under a central
idempotent `u` in which it is **faithful** (`hfaith`: an element of `Ru` annihilating `R f R` is
zero), and suppose every `R`-linear map `R f R → R` is right multiplication by a ring element
(`hext`).  Then `Z(fRf) = f Z(R) f`.

The two instantiations of `hext` used downstream are injectivity of `Ru`
(`cornerCenter_eq_centerCorner_of_isInjectiveCorner`) and fullness of `f`
(`cornerCenter_eq_centerCorner_of_isFull`). -/
theorem cornerCenter_eq_centerCorner_of_bimodule_extension
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {u f : R} (hu : IsIdempotentElem u) (huc : u ∈ Set.center R) (huf : f * u = f)
    (hfaith : ∀ c : R, c * u = c → (∀ a b : R, c * (a * f * b) = 0) → c = 0)
    (hext : ∀ φ : twoSidedIdealOf f →ₗ[R] R,
      (∀ (y r : R) (hy : y ∈ twoSidedIdealOf f) (hyr : y * r ∈ twoSidedIdealOf f),
        φ ⟨y * r, hyr⟩ = φ ⟨y, hy⟩ * r) →
      ∃ z : R, ∀ (y : R) (hy : y ∈ twoSidedIdealOf f), φ ⟨y, hy⟩ = y * z)
    (hf : IsIdempotentElem f) :
    cornerCenter f = centerCorner f := by
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hf)
  rintro x ⟨⟨s, hs⟩, hcomm⟩
  have hucomm := Semigroup.mem_center_iff.mp huc
  -- basic Peirce facts about `x`
  have hxf : x = f * x * f := by
    rw [← hs]
    change f * s * f = f * (f * s * f) * f
    exact (corner_eq_self hf s).symm
  have hcomm' : ∀ r : R, x * (f * r * f) = (f * r * f) * x := fun r => hcomm _ ⟨r, rfl⟩
  have hxfr : x * f = x := by
    conv_lhs => rw [hxf]
    rw [mul_assoc, hf.eq, ← hxf]
  have hxu : x * u = x := by
    calc x * u = f * x * f * u := by rw [← hxf]
      _ = f * x * (f * u) := by rw [mul_assoc]
      _ = x := by rw [huf, ← hxf]
  -- the two linear-combination maps
  set T : (R × R →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R (fun p : R × R => p.1 * f * p.2) with hT
  set S : (R × R →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R (fun p : R × R => p.1 * x * p.2) with hS
  have hTsingle : ∀ a b c : R, T (Finsupp.single (a, b) c) = c * (a * f * b) := by
    intro a b c; simp [hT, Finsupp.linearCombination_single, smul_eq_mul]
  have hSsingle : ∀ a b c : R, S (Finsupp.single (a, b) c) = c * (a * x * b) := by
    intro a b c; simp [hS, Finsupp.linearCombination_single, smul_eq_mul]
  have hTu : ∀ t, T t * u = T t := by
    intro t
    refine linearCombination_mul_eq_self _ (fun p => ?_) t
    calc p.1 * f * p.2 * u = p.1 * f * (u * p.2) := by rw [mul_assoc, hucomm p.2]
      _ = p.1 * (f * u) * p.2 := by noncomm_ring
      _ = p.1 * f * p.2 := by rw [huf]
  have hSu : ∀ t, S t * u = S t := by
    intro t
    refine linearCombination_mul_eq_self _ (fun p => ?_) t
    calc p.1 * x * p.2 * u = p.1 * x * (u * p.2) := by rw [mul_assoc, hucomm p.2]
      _ = p.1 * (x * u) * p.2 := by noncomm_ring
      _ = p.1 * x * p.2 := by rw [hxu]
  -- the key Peirce identity: compressing `S t` into `fRf` is compressing `T t` and multiplying
  -- by `x`
  have hkey : ∀ (t : R × R →₀ R) (p q : R), f * p * S t * q * f = (f * p * T t * q * f) * x := by
    intro t
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · intro p q; simp
    · intro t₁ t₂ h₁ h₂ p q
      simp only [map_add, mul_add, add_mul, h₁, h₂]
    · rintro ⟨a, b⟩ c p q
      rw [hSsingle, hTsingle]
      have e1 : f * p * (c * (a * x * b)) * q * f
          = f * p * c * a * (f * x * f) * (b * q * f) := by rw [← hxf]; noncomm_ring
      have e2 : f * p * c * a * (f * x * f) * (b * q * f)
          = (f * p * c * a * f) * (x * (f * (b * q) * f)) := by noncomm_ring
      rw [e1, e2, hcomm' (b * q)]
      calc (f * p * c * a * f) * ((f * (b * q) * f) * x)
          = f * p * c * a * (f * f) * (b * q) * f * x := by noncomm_ring
        _ = f * p * c * a * f * (b * q) * f * x := by rw [hf.eq]
        _ = f * p * (c * (a * f * b)) * q * f * x := by noncomm_ring
  -- well-definedness of `φ`
  have hker : LinearMap.ker T ≤ LinearMap.ker S := by
    intro t ht
    have hT0 : T t = 0 := ht
    have hz : ∀ p q : R, f * p * S t * q * f = 0 := by
      intro p q
      rw [hkey t p q, hT0]
      simp
    have hann : ∀ a b : R, S t * (a * f * b) = 0 := by
      intro a b
      refine hsemi _ fun r => ?_
      have hmid : S t * (a * f * b) * r * (S t * (a * f * b))
          = S t * a * (f * (b * r) * S t * a * f) * b := by noncomm_ring
      rw [hmid, hz (b * r) a]
      simp
    exact hfaith _ (hSu t) hann
  -- the bimodule map `φ : R f R → R`
  set φ : twoSidedIdealOf f →ₗ[R] R :=
    ((LinearMap.ker T).liftQ S hker).comp
      (T.quotKerEquivRange.symm : twoSidedIdealOf f →ₗ[R] _) with hφdef
  have hφ : ∀ (t : R × R →₀ R) (h : T t ∈ twoSidedIdealOf f), φ ⟨T t, h⟩ = S t := by
    intro t h
    have h2 : T.quotKerEquivRange.symm ⟨T t, h⟩ = (LinearMap.ker T).mkQ t :=
      LinearMap.quotKerEquivRange_symm_apply_image T t h
    simp only [hφdef, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [h2, Submodule.mkQ_apply, Submodule.liftQ_apply]
  -- `φ` is a *bimodule* map: right multiplication by `r` shifts the generator index
  have hmemJ : ∀ a b : R, a * f * b ∈ twoSidedIdealOf f := fun a b => mem_twoSidedIdealOf f a b
  have hshift : ∀ (t : R × R →₀ R) (r : R),
      ∃ t' : R × R →₀ R, T t' = T t * r ∧ S t' = S t * r := by
    intro t r
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · exact ⟨0, by simp, by simp⟩
    · rintro t₁ t₂ ⟨t₁', h₁, h₁'⟩ ⟨t₂', h₂, h₂'⟩
      exact ⟨t₁' + t₂', by simp [map_add, h₁, h₂, add_mul], by simp [map_add, h₁', h₂', add_mul]⟩
    · rintro ⟨a, b⟩ c
      exact ⟨Finsupp.single (a, b * r) c, by rw [hTsingle, hTsingle]; noncomm_ring,
        by rw [hSsingle, hSsingle]; noncomm_ring⟩
  have hbimod : ∀ (y r : R) (hy : y ∈ twoSidedIdealOf f) (hyr : y * r ∈ twoSidedIdealOf f),
      φ ⟨y * r, hyr⟩ = φ ⟨y, hy⟩ * r := by
    rintro y r ⟨t, rfl⟩ hyr
    obtain ⟨t', h1, h2⟩ := hshift t r
    have e1 : (⟨T t * r, hyr⟩ : twoSidedIdealOf f) = ⟨T t', ⟨t', rfl⟩⟩ := by
      apply Subtype.ext
      exact h1.symm
    rw [e1, hφ t' ⟨t', rfl⟩, h2, hφ t ⟨t, rfl⟩]
  -- realize `φ` as right multiplication, normalized into `Ru`
  obtain ⟨z₀, hz₀⟩ := hext φ hbimod
  set z : R := z₀ * u with hz
  have hzu : z * u = z := by rw [hz, mul_assoc, hu.eq]
  have hzmul : ∀ (t : R × R →₀ R) (h : T t ∈ twoSidedIdealOf f), S t = T t * z := by
    intro t h
    have h1 : S t = T t * z₀ := by rw [← hφ t h]; exact hz₀ _ h
    calc S t = T t * z₀ := h1
      _ = T t * u * z₀ := by rw [hTu]
      _ = T t * (z₀ * u) := by rw [mul_assoc, hucomm z₀]
      _ = T t * z := by rw [hz]
  -- `z` is central
  have hcentral : ∀ r : R, r * z = z * r := by
    intro r
    set d : R := r * z - z * r with hd
    have hannd : ∀ a b : R, (a * f * b) * d = 0 := by
      intro a b
      obtain ⟨t, htt⟩ := hmemJ a b
      have h1 : S t = T t * z := hzmul t ⟨t, rfl⟩
      obtain ⟨t', h2, h2'⟩ := hshift t r
      have h3 : S t' = T t' * z := hzmul t' ⟨t', rfl⟩
      rw [h2', h2, h1] at h3
      have g1 : T t * (r * z) = T t * r * z := (mul_assoc _ _ _).symm
      have g2 : T t * (z * r) = T t * z * r := (mul_assoc _ _ _).symm
      rw [← htt, hd, mul_sub, g1, g2, h3, sub_self]
    have hannd' : ∀ a b : R, d * (a * f * b) = 0 := by
      intro a b
      refine hsemi _ fun r' => ?_
      have hmid : d * (a * f * b) * r' * (d * (a * f * b))
          = d * a * (f * (b * r' * d) * a * f) * b := by noncomm_ring
      have hz0 : f * (b * r' * d) * a * f = 0 := by
        have hone := hannd 1 (b * r')
        rw [one_mul] at hone
        calc f * (b * r' * d) * a * f = (f * (b * r') * d) * a * f := by noncomm_ring
          _ = 0 := by rw [hone]; simp
      rw [hmid, hz0]
      simp
    have hdu : d * u = d := by
      have e1 : r * z * u = r * z := by rw [mul_assoc, hzu]
      have e2 : z * r * u = z * r := by rw [mul_assoc, hucomm r, ← mul_assoc, hzu]
      rw [hd, sub_mul, e1, e2]
    have hd0 : d = 0 := hfaith d hdu hannd'
    rw [hd] at hd0
    exact sub_eq_zero.mp hd0
  -- conclude
  have hfz : f * z = x := by
    have h1 : T (Finsupp.single (1, 1) 1) = f := by rw [hTsingle]; simp
    have h2 : S (Finsupp.single (1, 1) 1) = x := by rw [hSsingle]; simp
    have h3 := hzmul (Finsupp.single (1, 1) 1) ⟨_, rfl⟩
    rw [h1, h2] at h3
    exact h3.symm
  refine ⟨z, ?_, ?_⟩
  · rw [Semigroup.mem_center_iff]; exact fun g => hcentral g
  · change f * z * f = x
    rw [hfz, hxfr]

/-- `cornerCenter_eq_centerCorner_of_bimodule_extension` with the extension hypothesis stated for
*all* linear maps out of `R f R` — the form supplied by injectivity of a corner. -/
theorem cornerCenter_eq_centerCorner_of_extension
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {u f : R} (hu : IsIdempotentElem u) (huc : u ∈ Set.center R) (huf : f * u = f)
    (hfaith : ∀ c : R, c * u = c → (∀ a b : R, c * (a * f * b) = 0) → c = 0)
    (hext : ∀ φ : twoSidedIdealOf f →ₗ[R] R,
      ∃ z : R, ∀ (y : R) (hy : y ∈ twoSidedIdealOf f), φ ⟨y, hy⟩ = y * z)
    (hf : IsIdempotentElem f) :
    cornerCenter f = centerCorner f :=
  cornerCenter_eq_centerCorner_of_bimodule_extension hsemi hu huc huf hfaith
    (fun φ _ => hext φ) hf

/-! ### Berberian 3.26 -/

/-- **Berberian 3.26 (= L. Jérémy [15, Lemma 0.2]), in relativized elementwise form.**

If `R` is semiprime, left nonsingular and left CS (so that central covers exist), `w` is a central
idempotent whose associated left ideal `Rw` is an injective left `R`-module, and `f` is an
idempotent under `w`, then the corner `fRf` has center `f Z(R) f`.

Faithfulness is arranged by replacing `w` with the central cover `C(f) ≤ w`
(`exists_centralCover`); only `IsInjectiveCorner w` uses injectivity. -/
theorem cornerCenter_eq_centerCorner_of_isInjectiveCorner
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hns : IsLeftNonsingular R) (hcs : IsCSRing R)
    {w f : R} (hw : IsIdempotentElem w) (hwc : w ∈ Set.center R) (hinj : IsInjectiveCorner w)
    (hf : IsIdempotentElem f) (hfw : f * w = f) :
    cornerCenter f = centerCorner f := by
  have hwcomm := Semigroup.mem_center_iff.mp hwc
  obtain ⟨u, hu, huc, huf, humin, hfaith⟩ := exists_centralCover hsemi hns hcs f
  have hucomm := Semigroup.mem_center_iff.mp huc
  have hfu : f * u = f := by rw [hucomm f]; exact huf
  have huw : u * w = u := humin w hw hwc (by rw [← hwcomm f]; exact hfw)
  refine cornerCenter_eq_centerCorner_of_extension hsemi hu huc hfu hfaith ?_ hf
  intro φ
  refine hinj (twoSidedIdealOf f) (fun y hy => ?_) φ
  have hyu : y * u = y := mul_eq_self_of_mem_twoSidedIdealOf huc hfu hy
  calc y * w = y * u * w := by rw [hyu]
    _ = y * (u * w) := mul_assoc ..
    _ = y := by rw [huw, hyu]

/-! ### The Morita case: full idempotents, and simple rings -/

/-- **A full idempotent has compressible corner.**  If `R` is semiprime and `f` is an idempotent
with `1 = ∑ᵢ aᵢ f bᵢ` (i.e. `R f R = R`: `f` is a *full* idempotent), then `Z(fRf) = f Z(R) f`.

This is the elementwise shadow of the Morita equivalence between `R` and `fRf` for a full
idempotent, and it needs no injectivity at all: `R f R = R`, so the bimodule map `φ` is defined on
all of `R` and is right multiplication by `φ 1`. -/
theorem cornerCenter_eq_centerCorner_of_isFull
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) {f : R} (hf : IsIdempotentElem f)
    {n : ℕ} {a b : Fin n → R} (hfull : ∑ i, a i * f * b i = 1) :
    cornerCenter f = centerCorner f := by
  have htop : twoSidedIdealOf f = ⊤ := twoSidedIdealOf_eq_top hfull
  have hone : (1 : R) ∈ twoSidedIdealOf f := by rw [htop]; trivial
  refine cornerCenter_eq_centerCorner_of_extension hsemi IsIdempotentElem.one Set.one_mem_center
    (mul_one f) ?_ ?_ hf
  · -- faithfulness is automatic: `c = c * 1 = ∑ᵢ c (aᵢ f bᵢ) = 0`
    intro c _ hc
    calc c = c * 1 := (mul_one c).symm
      _ = c * ∑ i, a i * f * b i := by rw [hfull]
      _ = ∑ i, c * (a i * f * b i) := by rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun i _ => hc _ _
  · -- the extension is trivial: `φ y = φ (y • 1) = y * φ 1`
    intro φ
    refine ⟨φ ⟨1, hone⟩, fun y hy => ?_⟩
    have hy1 : (⟨y, hy⟩ : twoSidedIdealOf f) = y • ⟨1, hone⟩ := by
      apply Subtype.ext
      simp [smul_eq_mul]
    rw [hy1, map_smul, smul_eq_mul]

/-- The corner of the zero idempotent is trivially compressible. -/
theorem cornerCenter_zero : cornerCenter (0 : R) = centerCorner (0 : R) := by
  ext y
  constructor
  · rintro ⟨⟨r, hr⟩, -⟩
    exact ⟨1, Set.one_mem_center, by rw [← hr]; simp⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨⟨0, by simp⟩, by rintro _ ⟨r, rfl⟩; simp⟩

/-- **A simple ring is semiprime**, elementwise: if `a ≠ 0` then `1 = ∑ᵢ sᵢ a tᵢ`, so
`a = ∑ᵢ (a sᵢ a) tᵢ = 0`, a contradiction. -/
theorem isSemiprime_of_isSimpleRing [IsSimpleRing R] :
    ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  intro a ha
  by_contra h0
  obtain ⟨n, s, t, hsum⟩ := SimpleRing.exists_sum_mul_mul_eq_one h0
  refine h0 ?_
  calc a = a * 1 := (mul_one a).symm
    _ = a * ∑ i, s i * a * t i := by rw [hsum]
    _ = ∑ i, a * (s i * a * t i) := by rw [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
          have hi : a * (s i * a * t i) = a * s i * a * t i := by noncomm_ring
          rw [hi, ha (s i), zero_mul]

/-- **Every simple ring is compressible** (`PROP_000144`): a nonzero idempotent of a simple ring is
full, so `cornerCenter_eq_centerCorner_of_isFull` applies.

DART records only two sufficient conditions for compressibility, `LOG_000369`
(continuous + von Neumann regular) and `LOG_000370` (abelian); *simple ⟹ compressible* is not
among them, and is not implied by them: `M₂(A₁(ℚ))` is simple, has non-central idempotents (so is
not abelian) and is not von Neumann regular.  (A simple *domain* is abelian, hence already covered
by `LOG_000370`; the content is for simple rings with nontrivial idempotents.) -/
theorem p144_of_isSimpleRing [IsSimpleRing R] : P144 R := by
  intro e he
  by_cases he0 : e = 0
  · subst he0; exact cornerCenter_zero
  · obtain ⟨n, s, t, hsum⟩ := SimpleRing.exists_sum_mul_mul_eq_one he0
    exact cornerCenter_eq_centerCorner_of_isFull isSemiprime_of_isSimpleRing he hsum

end DartLean
