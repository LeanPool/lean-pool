/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Localization.SmallCriterion
public import LeanPool.Dart.Proofs.Modules.Hereditary
public import LeanPool.Dart.Proofs.Annihilators.Rickart

/-! # Small's Theorem 2: a left Noetherian left Rickart ring is a left Ore ring

This file is **stage 3** of the chain leading to L. W. Small, *Hereditary rings*, Proc. Nat. Acad.
Sci. U.S.A. **55** (1966), 25–27, **Theorem 2, p. 26**: *a (right) Noetherian (right) hereditary
ring has a classical (right) quotient ring.*  Small's PNAS note states the theorem without proof;
the argument formalized here is McConnell–Robson, *Noncommutative Noetherian Rings*, **§5.4.2,
p. 160**, on top of their §4.1.  Everything is the mirrored **left-handed** reading, this repo's
convention.

Stages 1 and 2 (`DartLean/Slop/ChainConditions/ReducedRank.lean`,
    `DartLean/Slop/Localization/SmallCriterion.lean`) reduced the
theorem to **Small's criterion**

  `Small.isLeftOreRing_of_regMod_nilRad_le : IsNoetherianRing R →
      (∀ c ∈ regMod (nilRad R), c ∈ nonZeroDivisors R) → IsLeftOreRing R`,

so all that is left here is to produce `C(N) ⊆ C(0)` for `N = nilRad R`, which is MR 5.4.2's first
half.  The route:

1. `isLeftRickartRing_of_isLeftHereditaryRing` — **left hereditary ⟹ left Rickart**.  `R c` is a
   projective left ideal, so the surjection `R ↠ R c`, `x ↦ x c`, splits; the resulting idempotent
   endomorphism of `R` is right multiplication by an idempotent `f`, and `l(c) = R (1 - f)`.
   (This step uses only that **principal** left ideals are projective, which is why the main
   theorem below takes the Rickart hypothesis; see the remark at the end of `T100045`.)
2. `orthogonallyFinite_of_isNoetherianRing` — a left Noetherian ring has finite left uniform
   dimension, and an infinite orthogonal family of nonzero idempotents `fₙ` would make the left
   ideals `R fₙ` an infinite independent family.
3. `Rickart.lean`'s `isRightBaerRing_of_isLeftRickartRing` — **Small's theorem** (Lam (7.55)):
   left Rickart + orthogonally finite ⟹ right Baer ⟹ right Rickart.  This is exactly MR 5.4.2's
   "we aim to complete the proof by a symmetric argument" paragraph, already formalized.
4. `eq_zero_of_isIdempotentElem_of_mem_nilRad` — an idempotent of the (nil) prime radical is `0`.
5. `mem_nonZeroDivisors_of_mem_regMod_nilRad` — assembling: if `c` is regular modulo
   `N = nilRad R` then the idempotent generating `l(c)` lies in `l(c)`, hence is killed into `N`
   by `c`, hence lies in `N`, hence is `0`; so `l(c) = 0`.  The right-Rickart idempotent generating
   `r(c)` dies the same way, so `r(c) = 0` too and `c` is regular.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-! ## Left hereditary (indeed, left p.p.) ⟹ left Rickart -/

/-- **Principal left ideals projective ⟹ left Rickart.**

If `R c = Ideal.span {c}` is projective then the left `R`-linear surjection `φ : R ↠ R c`,
`x ↦ x c`, splits, say by `s`.  The idempotent endomorphism `p = s ∘ φ` of `R` is left
`R`-linear, so `p x = x * f` with `f = p 1`, and `f` is idempotent.  Since `s` is injective,
`x c = 0 ↔ p x = 0 ↔ x f = 0 ↔ x (1 - f) = x`, i.e. `l(c) = R (1 - f)`. -/
theorem isLeftRickartRing_of_projective_span_singleton
    (h : ∀ a : R, Module.Projective R (Ideal.span {a} : Ideal R)) : IsLeftRickartRing R := by
  intro a
  have hproj : Module.Projective R (Ideal.span {a} : Ideal R) := h a
  have hmem : ∀ x : R, Small.rightMul a x ∈ (Ideal.span {a} : Ideal R) := fun x =>
    Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
  set φ : R →ₗ[R] (Ideal.span {a} : Ideal R) :=
    LinearMap.codRestrict (Ideal.span {a} : Ideal R) (Small.rightMul a) hmem with hφ
  have hφapp : ∀ x : R, (φ x : R) = x * a := fun _ => rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property φ (LinearMap.id : _ →ₗ[R] _) hsurj
  have hs' : ∀ y : (Ideal.span {a} : Ideal R), φ (s y) = y := fun y =>
    congrArg (fun g => g y) hs
  have hsinj : Function.Injective s := by
    intro x y hxy
    rw [← hs' x, ← hs' y, hxy]
  set p : R →ₗ[R] R := s.comp φ with hp
  set f : R := p 1 with hf
  have hpapp : ∀ x : R, p x = x * f := by
    intro x
    have : p (x • (1 : R)) = x • p 1 := p.map_smul x 1
    simpa [smul_eq_mul] using this
  have hpp : ∀ x : R, p (p x) = p x := by
    intro x
    simp only [hp, LinearMap.comp_apply, hs']
  have hidem : IsIdempotentElem f := by
    have h1 := hpp 1
    rw [hpapp (p 1), ← hf] at h1
    exact h1
  have hkeriff : ∀ x : R, x * a = 0 ↔ x * f = 0 := by
    intro x
    constructor
    · intro hx
      have hφ0 : φ x = 0 := Subtype.ext (by rw [hφapp x, hx]; rfl)
      have hpx : p x = 0 := by simp only [hp, LinearMap.comp_apply, hφ0, map_zero]
      rw [hpapp x] at hpx
      exact hpx
    · intro hx
      have hpx : p x = 0 := by rw [hpapp x, hx]
      have hφ0 : φ x = 0 := by
        refine hsinj ?_
        rw [map_zero]
        exact hpx
      have := congrArg (Subtype.val) hφ0
      rw [hφapp x] at this
      exact this
  refine ⟨1 - f, hidem.one_sub, fun x => ?_⟩
  rw [hkeriff x, mul_sub, mul_one, sub_eq_self]

/-- **Left hereditary ⟹ left Rickart.** -/
theorem isLeftRickartRing_of_isLeftHereditaryRing (hR : IsLeftHereditaryRing R) :
    IsLeftRickartRing R :=
  isLeftRickartRing_of_projective_span_singleton fun _ => hR _

/-! ## Orthogonal finiteness from left Noetherianness -/

/-- **Finite left uniform dimension ⟹ orthogonally finite**: an infinite orthogonal family of
nonzero idempotents `fₙ` gives the infinite independent family of nonzero left ideals `R fₙ`.

(`DartLean/Slop/Modules/Semihereditary.lean` has the same statement for a ring `S` with a compatible
`R`-action, `orthogonallyFinite_of_hasFiniteUniformDimension`; the `S = R` case is redone here
rather than pulling that file's import closure in for one lemma.) -/
theorem orthogonallyFinite_of_hasFiniteUniformDimension_self
    (h : HasFiniteUniformDimension R R) : OrthogonallyFinite R := by
  rintro ⟨f, hf, hf0⟩
  refine h ⟨fun n => LinearMap.range (Small.rightMul (f n)), fun n hbot => hf0 n ?_, ?_⟩
  · have hbot' : LinearMap.range (Small.rightMul (f n)) = ⊥ := hbot
    have hmem : f n ∈ LinearMap.range (Small.rightMul (f n)) := ⟨f n, (hf.idem n).eq⟩
    rw [hbot', Submodule.mem_bot] at hmem
    exact hmem
  · intro n
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    have hker : (⨆ m, ⨆ _ : m ≠ n, LinearMap.range (Small.rightMul (f m)))
        ≤ LinearMap.ker (Small.rightMul (f n)) := by
      refine iSup_le fun m => iSup_le fun hmn => ?_
      rintro _ ⟨x, rfl⟩
      change x * f m * f n = 0
      rw [mul_assoc, hf.ortho hmn, mul_zero]
    have h0 : y * f n = 0 := hker hy2
    have hfix : y * f n = y := by
      obtain ⟨x, hx⟩ := hy1
      rw [← hx]
      change x * f n * f n = x * f n
      rw [mul_assoc, (hf.idem n).eq]
    rw [Submodule.mem_bot, ← hfix, h0]

/-- **A left Noetherian ring is orthogonally finite.** -/
theorem orthogonallyFinite_of_isNoetherianRing (h : IsNoetherianRing R) :
    OrthogonallyFinite R :=
  have := h
  orthogonallyFinite_of_hasFiniteUniformDimension_self
    hasFiniteUniformDimension_of_isNoetherian

/-! ## Idempotents in the prime radical -/

/-- **An idempotent of the prime radical is `0`**: the prime radical is nil
(`isNilpotent_of_mem_primeRadical`), and a nilpotent idempotent vanishes. -/
theorem eq_zero_of_isIdempotentElem_of_mem_nilRad {e : R} (he : IsIdempotentElem e)
    (hmem : e ∈ Small.nilRad R) : e = 0 := by
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hmem)
  calc e = e ^ (n + 1) := (he.pow_succ_eq n).symm
    _ = e ^ n * e := by rw [pow_succ]
    _ = 0 := by rw [hn, zero_mul]

/-! ## `C(N) ⊆ C(0)` for `N = nilRad R` -/

/-- **MR 5.4.2, first half** (left-handed): in a left Rickart, orthogonally finite ring, every
element regular modulo the prime radical is regular.

For `c ∈ C(N)`: the left Rickart condition gives an idempotent `e` with `l(c) = R e`; then
`e * e = e` puts `e ∈ l(c)`, i.e. `e c = 0 ∈ N`, and regularity of `c` modulo `N` forces `e ∈ N`,
so `e = 0` and `l(c) = 0`.  Small's theorem (Lam (7.55)) makes `R` right Rickart as well, and the
mirrored argument gives `r(c) = 0`. -/
theorem mem_nonZeroDivisors_of_mem_regMod_nilRad (hrick : IsLeftRickartRing R)
    (horth : OrthogonallyFinite R) {c : R} (hc : c ∈ Small.regMod (Small.nilRad R)) :
    c ∈ nonZeroDivisors R := by
  have hc' : (Ideal.Quotient.mk (Small.nilRad R) c) ∈ nonZeroDivisors (R ⧸ Small.nilRad R) :=
    (Small.mem_regMod _).mp hc
  have hcreg := mem_nonZeroDivisors_iff.mp hc'
  -- `l(c) = 0`
  have hleft : ∀ x : R, x * c = 0 → x = 0 := by
    obtain ⟨e, he, hx⟩ := hrick c
    have hec : e * c = 0 := (hx e).mpr he.eq
    have heN : e ∈ Small.nilRad R := by
      have : (Ideal.Quotient.mk (Small.nilRad R) e) * (Ideal.Quotient.mk _ c) = 0 := by
        rw [← map_mul, hec, map_zero]
      have h0 := hcreg.2 _ this
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have he0 : e = 0 := eq_zero_of_isIdempotentElem_of_mem_nilRad he heN
    intro x hxc
    have := (hx x).mp hxc
    rwa [he0, mul_zero, eq_comm] at this
  -- `r(c) = 0`
  have hright : ∀ x : R, c * x = 0 → x = 0 := by
    have hbaer : IsRightBaerRing R := isRightBaerRing_of_isLeftRickartRing hrick horth
    obtain ⟨e, he, hx⟩ := hbaer.isRightRickartRing c
    have hec : c * e = 0 := (hx e).mpr he.eq
    have heN : e ∈ Small.nilRad R := by
      have : (Ideal.Quotient.mk (Small.nilRad R) c) * (Ideal.Quotient.mk _ e) = 0 := by
        rw [← map_mul, hec, map_zero]
      have h0 := hcreg.1 _ this
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have he0 : e = 0 := eq_zero_of_isIdempotentElem_of_mem_nilRad he heN
    intro x hcx
    have := (hx x).mp hcx
    rwa [he0, zero_mul, eq_comm] at this
  exact mem_nonZeroDivisors_iff.mpr ⟨hright, hleft⟩

/-! ## Small's Theorem 2 -/

/-- **Small's Theorem 2** (L. W. Small, *Hereditary rings*, Proc. Nat. Acad. Sci. U.S.A. **55**
(1966), 25–27, Theorem 2, p. 26; proof: McConnell–Robson, *Noncommutative Noetherian Rings*,
§5.4.2, p. 160), left-handed and in Small's own strengthened form: **a left Noetherian left
Rickart (p.p.) ring satisfies the left Ore condition**, i.e. has a classical left quotient ring.

Small's note states the theorem for hereditary rings and then remarks (p. 27) that *"all the
theorems in this section remain true on replacing 'hereditary' by 'principal right ideals are
projective'"* — which is exactly the Rickart hypothesis taken here. -/
theorem isLeftOreRing_of_isLeftRickartRing_of_isNoetherianRing (hnoeth : IsNoetherianRing R)
    (hrick : IsLeftRickartRing R) : IsLeftOreRing R :=
  Small.isLeftOreRing_of_regMod_nilRad_le hnoeth fun _ hc =>
    mem_nonZeroDivisors_of_mem_regMod_nilRad hrick
      (orthogonallyFinite_of_isNoetherianRing hnoeth) hc

/-- **Small's Theorem 2** as stated in the PNAS note: a left Noetherian left hereditary ring
satisfies the left Ore condition. -/
theorem isLeftOreRing_of_isLeftHereditaryRing_of_isNoetherianRing (hnoeth : IsNoetherianRing R)
    (hher : IsLeftHereditaryRing R) : IsLeftOreRing R :=
  isLeftOreRing_of_isLeftRickartRing_of_isNoetherianRing hnoeth
    (isLeftRickartRing_of_isLeftHereditaryRing hher)

end DartLean
