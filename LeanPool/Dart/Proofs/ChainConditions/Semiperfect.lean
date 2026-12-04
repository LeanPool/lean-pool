/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Projective
public import LeanPool.Dart.Proofs.Modules.Superfluous
public import TauCeti.Algebra.Module.ProjectiveCover.Basic

/-! # Semiperfect and left perfect rings

Mathlib knows nothing about semiperfect or (Bass) perfect rings.  Tau Ceti has the class
`TauCeti.IsSemiperfectRing` (bridged to `IsSemiperfectRing` below in
`DartLean/Slop/TauCetiBridge/Semiperfect.lean`) but no perfect rings.  This file supplies the
definitions, the elementary implications between them, and the first genuinely non-formal theorem
of the layer:
over a semiperfect ring every simple left module has a projective cover, with an explicit
idempotent producing it.

References: Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), §§23–24 —
(23.18) for the definitions, (23.19) for `semiprimary ⟹ perfect ⟹ semiperfect`, (24.9)–(24.12)
for projective covers.  Lam works with right modules; everything is mirrored here to this repo's
left-handed convention, so `IsLeftPerfectRing` is *left* T-nilpotence of `J(R)` exactly as
`P97.left`/`P82.left` spell it.
-/

@[expose] public section

namespace DartLean

universe u v



section Defs

variable (R : Type u) [Ring R]

/-- **Idempotents lift modulo the Jacobson radical**: DART's `PROP_000026` ("lift/rad"), stated
elementwise so it can be used without touching the quotient ring. -/
def IdempotentsLiftModJacobson : Prop :=
  ∀ x : R, x * x - x ∈ Ring.jacobson R →
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ Ring.jacobson R

/-- A ring is **semiperfect** if `R ⧸ J(R)` is semisimple and idempotents lift modulo `J(R)`.

This is the "workhorse" characterisation (Lam, *FCNR*, (23.18) together with (23.6)); it is
side-neutral, and it agrees with DART's `PROP_000025` = `PROP_000024 ∧ PROP_000026` via
`isSemiperfectRing_iff_isArtinianRing`. -/
def IsSemiperfectRing : Prop :=
  IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IdempotentsLiftModJacobson R

/-- A ring is **left perfect** if `R ⧸ J(R)` is semisimple and `J(R)` is left T-nilpotent
(Bass; Lam, *FCNR*, (23.18), mirrored).  This is `P82.left` up to
`isLeftPerfectRing_iff_isArtinianRing`. -/
def IsLeftPerfectRing : Prop :=
  IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsLeftTNilpotent (Ring.jacobson R)

end Defs

section Basic

variable {R : Type u} [Ring R]

/-- Semisimplicity and Artinian-ness of `R ⧸ J(R)` agree, because that quotient is semiprimitive.
This is the bridge between the definitions in this file and DART's `P24` ("semilocal"), which is
phrased with `IsArtinianRing`. -/
theorem isSemisimpleRing_quotient_jacobson_iff_isArtinianRing :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) ↔ IsArtinianRing (R ⧸ Ring.jacobson R) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : IsSemisimpleModule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) := h
    infer_instance
  · have := h
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)

/-- `IsLeftPerfectRing` unfolded into DART's `P82.left` shape. -/
theorem isLeftPerfectRing_iff_isArtinianRing :
    IsLeftPerfectRing R ↔
      IsArtinianRing (R ⧸ Ring.jacobson R) ∧ IsLeftTNilpotent (Ring.jacobson R) :=
  and_congr_left' isSemisimpleRing_quotient_jacobson_iff_isArtinianRing

/-- `IsSemiperfectRing` unfolded into DART's `P25 = P24 ∧ P26` shape. -/
theorem isSemiperfectRing_iff_isArtinianRing :
    IsSemiperfectRing R ↔
      IsArtinianRing (R ⧸ Ring.jacobson R) ∧ IdempotentsLiftModJacobson R :=
  and_congr_left' isSemisimpleRing_quotient_jacobson_iff_isArtinianRing

/-- `IdempotentsLiftModJacobson` in the quotient-ring phrasing used by DART's `PROP_000026`. -/
theorem idempotentsLiftModJacobson_iff :
    IdempotentsLiftModJacobson R ↔
      ∀ x : R, IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) →
        ∃ e : R, IsIdempotentElem e ∧
          Ideal.Quotient.mk (Ring.jacobson R) e = Ideal.Quotient.mk (Ring.jacobson R) x := by
  simp only [IdempotentsLiftModJacobson, IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]

/-- A left T-nilpotent ideal is nil (apply the definition to a constant sequence).
Lam, *FCNR*, (23.14). -/
theorem IsLeftTNilpotent.isNilpotent {J : Ideal R} (hT : IsLeftTNilpotent J) {a : R}
    (ha : a ∈ J) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := hT (fun _ => a) (fun _ => ha)
  refine ⟨n + 1, ?_⟩
  rw [← hn, List.ofFn_const, List.prod_replicate]

/-- A product of `n` elements of an ideal `J`, taken in index order, lies in `J ^ n`. -/
theorem prod_ofFn_mem_pow {J : Ideal R} {f : ℕ → R} (hf : ∀ i, f i ∈ J) (n : ℕ) :
    (List.ofFn (fun i : Fin n => f i)).prod ∈ J ^ n := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul (by simpa using ih) (hf n)

/-- A nilpotent ideal is left T-nilpotent.  Lam, *FCNR*, (23.14). -/
theorem isLeftTNilpotent_of_isNilpotent {J : Ideal R} (h : IsNilpotent J) :
    IsLeftTNilpotent J := by
  obtain ⟨n, hn⟩ := h
  intro f hf
  refine ⟨n, ?_⟩
  have hmem := prod_ofFn_mem_pow hf (n + 1)
  rw [Submodule.pow_succ, hn, Submodule.zero_eq_bot, Submodule.bot_mul] at hmem
  simpa using hmem

/-- **A semiprimary ring is left perfect.**  Lam, *FCNR*, (23.19). -/
theorem IsSemiprimaryRing.isLeftPerfectRing [IsSemiprimaryRing R] : IsLeftPerfectRing R :=
  ⟨IsSemiprimaryRing.isSemisimpleRing, isLeftTNilpotent_of_isNilpotent
    IsSemiprimaryRing.isNilpotent⟩

/-- **Idempotents lift modulo a nil Jacobson radical.**  Lam, *FCNR*, (21.28); in Mathlib this is
`exists_isIdempotentElem_eq_of_ker_isNilpotent`, which asks only that the *kernel* be nil. -/
theorem idempotentsLiftModJacobson_of_nil (h : ∀ y ∈ Ring.jacobson R, IsNilpotent y) :
    IdempotentsLiftModJacobson R := by
  rw [idempotentsLiftModJacobson_iff]
  intro x hx
  have hker : ∀ y ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent y :=
    fun y hy => h y (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  exact exists_isIdempotentElem_eq_of_ker_isNilpotent _ hker _ ⟨x, rfl⟩ hx

/-- **A left perfect ring is semiperfect.**  Lam, *FCNR*, (23.19): left T-nilpotence of `J(R)`
makes it nil, and idempotents lift along a nil ideal. -/
theorem IsLeftPerfectRing.isSemiperfectRing (h : IsLeftPerfectRing R) : IsSemiperfectRing R :=
  ⟨h.1, idempotentsLiftModJacobson_of_nil fun _ hy => h.2.isNilpotent hy⟩

/-- A semiprimary ring is semiperfect. -/
theorem IsSemiprimaryRing.isSemiperfectRing [IsSemiprimaryRing R] : IsSemiperfectRing R :=
  IsSemiprimaryRing.isLeftPerfectRing.isSemiperfectRing

/-- A semisimple ring is left perfect (its radical is `⊥`). -/
theorem IsSemisimpleRing.isLeftPerfectRing [IsSemisimpleRing R] : IsLeftPerfectRing R := by
  have hbot : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
  refine ⟨isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr inferInstance, ?_⟩
  exact isLeftTNilpotent_of_isNilpotent
    ⟨1, by rw [Submodule.pow_one, hbot, Submodule.zero_eq_bot]⟩

/-- A semisimple ring is semiperfect. -/
theorem IsSemisimpleRing.isSemiperfectRing [IsSemisimpleRing R] : IsSemiperfectRing R :=
  IsSemisimpleRing.isLeftPerfectRing.isSemiperfectRing

end Basic

section Corner

variable {R : Type u} [Ring R] {e : R}

/-- Every element of the left ideal `R e` is fixed by right multiplication by an idempotent `e`. -/
theorem mul_self_of_mem_span_singleton (he : IsIdempotentElem e) {x : R}
    (hx : x ∈ Submodule.span R ({e} : Set R)) : x * e = x := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul, mul_assoc, he]

/-- `R e` is a direct summand of `R`, hence **projective**, for any idempotent `e`. -/
theorem projective_span_singleton_of_isIdempotentElem (he : IsIdempotentElem e) :
    Module.Projective R ↥(Submodule.span R ({e} : Set R)) :=
  he.projective_span_singleton

/-- `R e` is a cyclic, hence finitely generated, module. -/
instance : Module.Finite R ↥(Submodule.span R ({e} : Set R)) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e)

end Corner

section SimpleCovers

variable {R : Type u} [Ring R]

/-- The splitting of a maximal left ideal supplied by semisimplicity of `R ⧸ J(R)`: a left ideal
`K` with `m + K = R` and `m ∩ K = J(R)`.

This is the only place semisimplicity of the radical quotient is used; everything after it is
elementary idempotent bookkeeping inside `R`. -/
theorem exists_ideal_sup_eq_top_inf_le_jacobson
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R)) (m : Ideal R) :
    ∃ K : Ideal R, m ⊔ K = ⊤ ∧ m ⊓ K ≤ Ring.jacobson R ∧ Ring.jacobson R ≤ K := by
  have hss' : IsSemisimpleModule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) := hss
  obtain ⟨C, hC⟩ :=
    exists_isCompl (Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) m :
      Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R))
  refine ⟨Ideal.comap (Ideal.Quotient.mk (Ring.jacobson R)) C, ?_, ?_, ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : (Ideal.Quotient.mk (Ring.jacobson R)) x ∈
        Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) m ⊔ C := by
      rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hu
    have : x - a ∈ Ideal.comap (Ideal.Quotient.mk (Ring.jacobson R)) C := by
      simp only [Ideal.mem_comap, map_sub]
      rw [← huc]
      simpa using hc
    simpa using Submodule.add_mem_sup ha this
  · intro x hx
    have h1 : (Ideal.Quotient.mk (Ring.jacobson R)) x ∈
        Ideal.map (Ideal.Quotient.mk (Ring.jacobson R)) m ⊓ C :=
      ⟨Ideal.mem_map_of_mem _ hx.1, hx.2⟩
    rw [hC.inf_eq_bot] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro x hx
    simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]

/-- **Over a semiperfect ring every cyclic simple module `R ⧸ m` has a projective cover**, given
explicitly by an idempotent `e` with `R e + m = R` and `R e ∩ m ⊆ J(R) e`.

This is the module-free core of Lam, *FCNR*, (24.12) (whose general finitely generated statement
adds a decomposition of `M ⧸ J M` into simples on top of this).  The two ingredients are exactly
the two halves of `IsSemiperfectRing`: semisimplicity of `R ⧸ J(R)` splits `m` off, and
idempotent lifting turns the resulting "idempotent mod `J`" into a genuine idempotent of `R`. -/
theorem IsSemiperfectRing.exists_isProjectiveCover_quotient_maximal
    (hR : IsSemiperfectRing R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ e : R, IsIdempotentElem e ∧
      TauCeti.IsProjectiveCover (m.mkQ ∘ₗ (Submodule.span R ({e} : Set R)).subtype) ∧
      LinearMap.ker (m.mkQ ∘ₗ (Submodule.span R ({e} : Set R)).subtype) ≤
        Ring.jacobson R • (⊤ : Submodule R ↥(Submodule.span R ({e} : Set R))) := by
  obtain ⟨hss, hlift⟩ := hR
  have hJm : Ring.jacobson R ≤ m := Ring.jacobson_le_of_isMaximal m
  obtain ⟨K, hsup, hinf, hJK⟩ := exists_ideal_sup_eq_top_inf_le_jacobson hss m
  -- Split `1 = a + b` along `m ⊕ K`; then `b` is idempotent modulo `J(R)`.
  have h1 : (1 : R) ∈ m ⊔ K := by rw [hsup]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hba : b - b * b ∈ Ring.jacobson R := by
    refine hinf ⟨?_, ?_⟩
    · have hba' : b - b * b = b * a := by
        rw [eq_sub_of_add_eq hab, mul_sub, mul_one]
      rw [hba']
      exact m.mul_mem_left b ha
    · exact K.sub_mem hb (K.mul_mem_left b hb)
  obtain ⟨e, he, heb⟩ := hlift b (by
    rw [show b * b - b = -(b - b * b) by rw [neg_sub]]
    exact neg_mem hba)
  refine ⟨e, he, ?_⟩
  -- `e ∈ K`, so `R e ∩ m ⊆ J(R)`.
  have heK : e ∈ K := by
    rw [show e = (e - b) + b by abel]
    exact K.add_mem (hJK heb) hb
  have hkey : ∀ x ∈ Submodule.span R ({e} : Set R), x ∈ m → x ∈ Ring.jacobson R := by
    intro x hx hxm
    refine hinf ⟨hxm, ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact K.mul_mem_left r heK
  -- `R e + m = R`.
  have hspan : Submodule.span R ({e} : Set R) ⊔ m = ⊤ := by
    refine (Ideal.eq_top_iff_one _).mpr ?_
    have hone : (1 : R) - e ∈ m := by
      rw [show (1 : R) - e = a + (b - e) by rw [← hab]; abel]
      exact m.add_mem ha (hJm (by simpa using neg_mem heb))
    have := Submodule.add_mem_sup (Submodule.mem_span_singleton_self e) hone
    simpa using this
  have hkerle : LinearMap.ker (m.mkQ ∘ₗ (Submodule.span R ({e} : Set R)).subtype) ≤
      Ring.jacobson R • (⊤ : Submodule R ↥(Submodule.span R ({e} : Set R))) := by
    intro x hx
    have hxm : (x : R) ∈ m := by
      have := LinearMap.mem_ker.mp hx
      simpa [Submodule.Quotient.mk_eq_zero] using this
    have hxJ : (x : R) ∈ Ring.jacobson R := hkey x x.property hxm
    have hfix : ((x : R)) • (⟨e, Submodule.mem_span_singleton_self e⟩ :
        ↥(Submodule.span R ({e} : Set R))) = x :=
      Subtype.ext (mul_self_of_mem_span_singleton he x.property)
    rw [← hfix]
    exact Submodule.smul_mem_smul hxJ Submodule.mem_top
  refine ⟨⟨projective_span_singleton_of_isIdempotentElem he, ?_, ?_⟩, hkerle⟩
  · intro y
    obtain ⟨x, rfl⟩ := m.mkQ_surjective y
    have hx : x ∈ Submodule.span R ({e} : Set R) ⊔ m := by rw [hspan]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨u, hu⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    simpa using (Submodule.neg_mem _ hv)
  · exact (isSuperfluous_jacobson_smul_top (R := R)
      (M := ↥(Submodule.span R ({e} : Set R)))).mono hkerle

/-- **Every simple left module over a semiperfect ring has a projective cover**, of the form
`R e ↠ S` for an idempotent `e`.  Lam, *FCNR*, Ex. (24.3), forward direction. -/
theorem IsSemiperfectRing.exists_isProjectiveCover_of_isSimpleModule
    (hR : IsSemiperfectRing R) (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (e : R) (_ : IsIdempotentElem e) (f : ↥(Submodule.span R ({e} : Set R)) →ₗ[R] S),
      TauCeti.IsProjectiveCover f ∧
        LinearMap.ker f ≤ Ring.jacobson R • (⊤ : Submodule R ↥(Submodule.span R ({e} : Set R))) :=
          by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  set g : R →ₗ[R] S := LinearMap.toSpanSingleton R S x with hg
  have hrange : LinearMap.range g = ⊤ := by
    refine (eq_bot_or_eq_top (LinearMap.range g)).resolve_left fun hbot => hx ?_
    have : x ∈ LinearMap.range g := ⟨1, by simp [hg, LinearMap.toSpanSingleton_apply]⟩
    rw [hbot] at this
    simpa using this
  have hgsurj : Function.Surjective g := LinearMap.range_eq_top.mp hrange
  have hcoatom : IsCoatom (LinearMap.ker g) := LinearMap.isCoatom_ker_of_surjective hgsurj
  have hmax : Ideal.IsMaximal (LinearMap.ker g) := Ideal.isMaximal_def.mpr hcoatom
  obtain ⟨e, he, hcover, hkerle⟩ := hR.exists_isProjectiveCover_quotient_maximal hmax
  refine ⟨e, he, _, hcover.comp (g.quotKerEquivOfSurjective hgsurj).surjective
    (by rw [LinearEquiv.ker]; exact TauCeti.isSuperfluous_bot), ?_⟩
  refine le_trans (le_of_eq ?_) hkerle
  ext p
  simp [LinearMap.mem_ker]

end SimpleCovers

section PerfectCovers

variable {R : Type u} [Ring R]

/-- Over a **left perfect** ring, `P ↠ P ⧸ J(R) P` is a projective cover for *every* projective
module `P`, finitely generated or not.  Lam, *FCNR*, (24.11)(1), T-nilpotent case. -/
theorem IsLeftPerfectRing.isProjectiveCover_mkQ_jacobson_smul_top (h : IsLeftPerfectRing R)
    (P : Type v) [AddCommGroup P] [Module R P] [Module.Projective R P] :
    TauCeti.IsProjectiveCover (Submodule.mkQ (Ring.jacobson R • (⊤ : Submodule R P))) :=
  TauCeti.isProjectiveCover_mkQ_iff.mpr (isSuperfluous_smul_top_of_isLeftTNilpotent h.2)

/-- Over a **semiperfect** ring, `P ↠ P ⧸ J(R) P` is a projective cover for every finitely
generated projective module `P`.  Lam, *FCNR*, (24.11)(1), finitely generated case. -/
theorem isProjectiveCover_mkQ_jacobson_smul_top (P : Type v) [AddCommGroup P] [Module R P]
    [Module.Projective R P] [IsCoatomic (Submodule R P)] :
    TauCeti.IsProjectiveCover (Submodule.mkQ (Ring.jacobson R • (⊤ : Submodule R P))) :=
  TauCeti.isProjectiveCover_mkQ_iff.mpr isSuperfluous_jacobson_smul_top

end PerfectCovers

end DartLean
