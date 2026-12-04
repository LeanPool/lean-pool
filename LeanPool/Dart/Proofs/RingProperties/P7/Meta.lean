/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.RingProperties.P7.Def

/-! ## MP6 / MP5: (arbitrary / finite) products of Baer rings are Baer

For a family `R i` of Baer rings and `X ⊆ ∀ i, R i`, the left annihilator of `X` decomposes
coordinatewise: `y ∈ leftAnnihilator X ↔ ∀ i, y i ∈ leftAnnihilator (proj i '' X)`, and each
coordinate annihilator is `Ideal.span {e i}` for an idempotent `e i` by Baer-ness of `R i`. The
tuple `e := fun i => e i` is then idempotent (pointwise) and `Ideal.span {e} = leftAnnihilator X`
(the forward direction of this last fact uses the axiom of choice to promote `∀ i, ∃ a, ...` to
`∃ a, ∀ i, ...`, handled here by `choose`). -/

@[expose] public section

namespace DartLean

open MulOpposite



@[dart_metaproperty]
theorem MP6_P7 : MP6 P7 := by
  dsimp [MP6, P7]
  intro ι _ R _ hi X
  choose e he hspan using fun i => (P7.isCompl_iff_eq_span _).mp (hi i ((fun x => x i) '' X))
  refine (P7.isCompl_iff_eq_span _).mpr ⟨e, ?_, ?_⟩
  · change e * e = e
    funext i
    exact he i
  · ext y
    simp only [mem_leftAnnihilator]
    constructor
    · intro hy
      rw [Submodule.mem_span_singleton]
      have hcoord : ∀ i, y i ∈ Ideal.span ({e i} : Set (R i)) := by
        intro i
        rw [← hspan i]
        rintro z ⟨x, hx, rfl⟩
        have := hy x hx
        simpa using congrFun this i
      choose a ha using fun i => Submodule.mem_span_singleton.mp (hcoord i)
      exact ⟨a, funext ha⟩
    · intro hy x hx
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨a, ha⟩ := hy
      funext i
      simp only [Pi.mul_apply, Pi.zero_apply]
      have hai : (a * e) i = y i := congrFun ha i
      simp only [Pi.mul_apply] at hai
      have hcoord : y i ∈ Ideal.span ({e i} : Set (R i)) :=
        Submodule.mem_span_singleton.mpr ⟨a i, hai⟩
      rw [← hspan i] at hcoord
      exact hcoord (x i) ⟨x, hx, rfl⟩

/-! ## MP7 / MP8: any / full-idempotent corners of Baer rings are Baer

Classical fact for Baer rings (e.g. Berberian, *Baer \*-Rings*): if `R` is Baer and `e` is any
idempotent, the corner `eRe` is again Baer. Given `Y ⊆ eRe`, apply Baer-ness of `R` to
`Z := (Subtype.val '' Y) ∪ {1 - e} ⊆ R`, giving an idempotent `h` with `leftAnnihilator Z = R h`.
Since `1 - e ∈ Z`, `h * (1 - e) = 0`, i.e. `h * e = h`. Set `h' := e * h`; then `h'` is idempotent
(`(eh)(eh) = e(he)h = eh·h = eh`), lies in the corner (`e h' = h'` trivially, and
`h' e = ehe = e(he) = eh = h'`). For `x` already known to lie in the corner (so `e * x = x`,
`x * e = x`), membership in `leftAnnihilator Y` (computed inside the corner) matches membership in
`leftAnnihilator Z` (the `1 - e` part of `Z` is annihilated automatically by such `x`), which
`h`/`h'` characterize: `h * h' = h`, so any `y = r * h` (from `leftAnnihilator Z = R h`) satisfies
`y = y * h'` once `y` is itself in the corner (substituting `h = h * h'` into `y = r * h`). This
gives the summand decomposition of `leftAnnihilator Y` by the idempotent `h'` of the corner. -/

@[dart_metaproperty]
theorem MP7_P7 : MP7 P7 := by
  dsimp [MP7, P7]
  intro R _ e idem hP Y
  have hSmem : ∀ x : R, x ∈ Subsemigroup.corner e ↔ (e * x = x ∧ x * e = x) :=
    fun x => Subsemigroup.mem_corner_iff idem
  set Z : Set R := (Subtype.val '' Y) ∪ {1 - e} with hZ
  obtain ⟨N, hN⟩ := hP Z
  obtain ⟨h, hh_idem, hh_span⟩ := (P7.isCompl_iff_eq_span _).mp ⟨N, hN⟩
  have hh_mem : h ∈ leftAnnihilator Z := by rw [hh_span]; exact Ideal.mem_span_singleton_self h
  have he_ann : h * (1 - e) = 0 := hh_mem (1 - e) (Or.inr rfl)
  have he : h * e = h := by
    have h2 := he_ann; rw [mul_sub, mul_one, sub_eq_zero] at h2; exact h2.symm
  set h' : R := e * h with hh'
  have hh'_idem : h' * h' = h' := by
    change (e * h) * (e * h) = e * h
    have step1 : (e * h) * (e * h) = e * (h * e) * h := by noncomm_ring
    rw [step1, he, mul_assoc, hh_idem.eq]
  have hh'_mem_e : e * h' = h' := by rw [hh', ← mul_assoc, idem.eq]
  have hh'_mem_e' : h' * e = h' := by rw [hh', mul_assoc, he]
  have hh'_mem_S : h' ∈ Subsemigroup.corner e := (hSmem h').mpr ⟨hh'_mem_e, hh'_mem_e'⟩
  have hhh' : h * h' = h := by
    change h * (e * h) = h
    calc h * (e * h) = (h * e) * h := by rw [mul_assoc]
      _ = h * h := by rw [he]
      _ = h := hh_idem.eq
  refine (P7.isCompl_iff_eq_span (R := idem.Corner) (leftAnnihilator Y)).mpr
    ⟨(⟨h', hh'_mem_S⟩ : idem.Corner), ?_, ?_⟩
  · exact Subtype.ext hh'_idem
  · ext w
    simp only [mem_leftAnnihilator]
    constructor
    · intro hy
      obtain ⟨he_y, hy_e⟩ := (hSmem (Subtype.val w)).mp w.property
      have hyL : Subtype.val w ∈ leftAnnihilator Z := by
        rintro z hz
        rcases hz with ⟨y0, hy0, rfl⟩ | hz
        · exact Subtype.ext_iff.mp (hy y0 hy0)
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          rw [mul_sub, mul_one, hy_e, sub_self]
      rw [hh_span, Submodule.mem_span_singleton] at hyL
      obtain ⟨r, hr⟩ := hyL
      rw [smul_eq_mul] at hr
      have hyh' : Subtype.val w * h' = Subtype.val w := by rw [← hr, mul_assoc, hhh']
      exact Submodule.mem_span_singleton.mpr ⟨w, Subtype.ext hyh'⟩
    · intro hmem x hx
      obtain ⟨v, hs⟩ := Submodule.mem_span_singleton.mp hmem
      have hs' : Subtype.val v * h' = Subtype.val w := Subtype.ext_iff.mp hs
      apply Subtype.ext
      change Subtype.val w * Subtype.val x = 0
      have hxZ : Subtype.val x ∈ Z := Or.inl ⟨x, hx, rfl⟩
      have hhx : h * Subtype.val x = 0 := hh_mem (Subtype.val x) hxZ
      have hh'x : h' * Subtype.val x = 0 := by
        change (e * h) * Subtype.val x = 0
        rw [mul_assoc, hhx, mul_zero]
      rw [← hs', mul_assoc, hh'x, mul_zero]

/-! ## MP10: the center of a Baer ring is Baer

Classical fact (Kaplansky, *Rings of Operators*; Berberian, *Baer \*-Rings*): for `Y` a subset of
the center of a Baer ring `R`, `leftAnnihilator Y = Ideal.span {e}` for an idempotent `e`
(left-Baer applied to `X := Subtype.val '' Y`), and moreover `e` is forced to be *central*.
Applying the *right*-Baer property (`P7.symmetric`) to `X` (via `Rᵐᵒᵖ`) produces `f : R` with
`rightAnnihilator X = {f * c | c}`. Since `X` is central, `leftAnnihilator X` and
`rightAnnihilator X` coincide as sets (`x * y = y * x` for `y ∈ X` central), so cross-membership
(`e` is trivially in `leftAnnihilator X`, hence in `rightAnnihilator X`, giving `f * e = e`;
dually `f` is trivially in `rightAnnihilator X`, hence in `leftAnnihilator X` — i.e.
`f ∈ Ideal.span {e}` — giving `f * e = f`) forces `e = f`. With `e = f`, the two principal-ideal
identities (`x * e = x` for `x ∈ Ideal.span {e}`, and `f * x = x` for `x ∈ rightAnnihilator X`,
i.e. `e * x = x` for such `x` once `e = f`) combine: `a * e ∈ leftAnnihilator X` trivially, so
`e * (a * e) = a * e`; and `e * a ∈ leftAnnihilator X` (it lies in `rightAnnihilator X` trivially
as `f * a`, hence via the central coincidence in `leftAnnihilator X`), so `(e * a) * e = e * a`.
Associativity then gives `e * a = a * e`, i.e. `e` is central. Finally, since `e` is central,
`Subring.center R ∩ Ideal.span {e} = (Subring.center R) * e` (any `x` in the intersection is a
central witness for itself, using `x * e = x`), giving the required decomposition of
`leftAnnihilator Y` inside the center. -/

@[dart_metaproperty]
theorem MP10_P7 : MP10 P7 := by
  dsimp [MP10, P7]
  intro R _ hP Y
  set X : Set R := Subtype.val '' Y with hX
  have hXcentral : ∀ x ∈ X, ∀ g : R, g * x = x * g := by
    rintro x ⟨y, hy, rfl⟩ g
    exact Subring.mem_center_iff.mp y.property g
  obtain ⟨N, hN⟩ := hP X
  obtain ⟨e, he_idem, he_span⟩ := (P7.isCompl_iff_eq_span _).mp ⟨N, hN⟩
  -- left and right annihilators of the central set `X` coincide as sets.
  have hlr : ∀ b : R, b ∈ leftAnnihilator X ↔ b ∈ rightAnnihilator X := by
    intro b
    constructor
    · intro hb x hx; rw [← hXcentral x hx b]; exact hb x hx
    · intro hb x hx; rw [hXcentral x hx b]; exact hb x hx
  -- apply the right-Baer property to `X` (via `Rᵐᵒᵖ`) to get `f` with `rightAnnihilator X = {f *
  -- c | c}`.
  set Xop : Set Rᵐᵒᵖ := op '' X with hXop
  obtain ⟨Nop, hNop⟩ := P7.symmetric hP Xop
  obtain ⟨fop, hfop_idem, hfop_span⟩ := (P7.isCompl_iff_eq_span _).mp ⟨Nop, hNop⟩
  set f : R := unop fop with hf
  have hfop_eq : fop = op f := (op_unop fop).symm
  have hf_idem : f * f = f := by
    have h2 := hfop_idem.eq
    rw [hfop_eq, ← op_mul] at h2
    exact op_injective h2
  have hrightChar : ∀ b : R, b ∈ rightAnnihilator X ↔ ∃ c : R, f * c = b := by
    intro b
    rw [← op_mem_leftAnnihilator_op_image (X := X) (y := b), ← hXop, hfop_span,
        Submodule.mem_span_singleton]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨unop d, ?_⟩
      apply op_injective
      rw [op_mul, op_unop, ← hfop_eq, ← smul_eq_mul]
      exact hd
    · rintro ⟨c, rfl⟩
      exact ⟨op c, by rw [smul_eq_mul, hfop_eq, ← op_mul]⟩
  -- key identities for elements of `leftAnnihilator X = Ideal.span {e}`.
  have key1 : ∀ x ∈ Ideal.span ({e} : Set R), x * e = x := by
    intro x hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul] at hc
    rw [← hc, mul_assoc, he_idem.eq]
  have key2f : ∀ x, x ∈ rightAnnihilator X → f * x = x := by
    intro x hx
    obtain ⟨c, hc⟩ := (hrightChar x).mp hx
    rw [← hc, ← mul_assoc, hf_idem]
  -- `e ∈ leftAnnihilator X` trivially, hence `e ∈ rightAnnihilator X`, hence `f * e = e`.
  have he_mem_L : e ∈ leftAnnihilator X := by
    rw [he_span]; exact Ideal.mem_span_singleton_self e
  have hfe_e : f * e = e := key2f e ((hlr e).mp he_mem_L)
  -- `f ∈ rightAnnihilator X` trivially, hence `f ∈ leftAnnihilator X`, hence `f * e = f`.
  have hf_mem_R : f ∈ rightAnnihilator X := (hrightChar f).mpr ⟨1, mul_one f⟩
  have hf_mem_L : f ∈ leftAnnihilator X := (hlr f).mpr hf_mem_R
  have hfe_f : f * e = f := key1 f (by rw [← he_span]; exact hf_mem_L)
  have heq : e = f := by rw [← hfe_e, hfe_f]
  have key2 : ∀ x ∈ leftAnnihilator X, e * x = x := by
    intro x hx
    rw [heq]
    exact key2f x ((hlr x).mp hx)
  -- centrality of `e`.
  have he_central : e ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro a
    have hae_mem : a * e ∈ Ideal.span ({e} : Set R) :=
      Submodule.mem_span_singleton.mpr ⟨a, smul_eq_mul a e⟩
    have hea_mem_L : e * a ∈ leftAnnihilator X := by
      rw [heq]
      exact (hlr _).mpr ((hrightChar (f * a)).mpr ⟨a, rfl⟩)
    have hea_mem : e * a ∈ Ideal.span ({e} : Set R) := by rw [← he_span]; exact hea_mem_L
    have h1 : (e * a) * e = e * a := key1 _ hea_mem
    have h2 : e * (a * e) = a * e := key2 _ (by rw [he_span]; exact hae_mem)
    rw [← mul_assoc] at h2
    rw [h1] at h2
    exact h2.symm
  -- finish: the center's annihilator of `Y` is spanned by `e` (as an element of the center).
  refine (P7.isCompl_iff_eq_span (R := Subring.center R) (leftAnnihilator Y)).mpr
    ⟨(⟨e, he_central⟩ : Subring.center R), Subtype.ext he_idem.eq, ?_⟩
  ext w
  simp only [mem_leftAnnihilator]
  constructor
  · intro hy
    have hyL : Subtype.val w ∈ leftAnnihilator X := by
      rintro z ⟨y', hy', rfl⟩
      exact Subtype.ext_iff.mp (hy y' hy')
    rw [he_span, Submodule.mem_span_singleton] at hyL
    obtain ⟨c, hc⟩ := hyL
    rw [smul_eq_mul] at hc
    refine Submodule.mem_span_singleton.mpr ⟨w, ?_⟩
    apply Subtype.ext
    change Subtype.val w * e = Subtype.val w
    rw [← hc, mul_assoc, he_idem.eq]
  · intro hmem x hx
    obtain ⟨v, hs⟩ := Submodule.mem_span_singleton.mp hmem
    have hs' : Subtype.val v * e = Subtype.val w := Subtype.ext_iff.mp hs
    apply Subtype.ext
    change Subtype.val w * Subtype.val x = 0
    have hxX : Subtype.val x ∈ X := ⟨x, hx, rfl⟩
    have hex0 : e * Subtype.val x = 0 := he_mem_L (Subtype.val x) hxX
    rw [← hs', mul_assoc, hex0, mul_zero]

end DartLean
