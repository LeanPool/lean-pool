/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P5.Meta

/-! # The Jacobson radical of the centre

Shared infrastructure for the `MP10` (centre) column on the whole *Jacobson-radical* family of
DART properties (`P6`, `P20`, `P21`, `P22`, `P24`, `P25`, `P26`, `P28`, `P29`, `P30`,
`P31`).  Everything here is organised around two elementary facts and one classical theorem.

* **A central unit of `R` is a unit of `Z(R)`** (`Center.isUnit_of_isUnit_val`): the inverse of a
  central unit is central.  Equivalently, `Z(R)` is a *unit-closed* subring of `R` — this is the
  only property of the centre that the whole file uses, and it is exactly the hypothesis of
  Camps–Dicks' criterion.
* **`Z(R) ∩ J(R) ⊆ J(Z(R))`** (`Center.jacCenter_le_jacobson`): immediate from the unit-closedness
  and the characterisation `x ∈ J(R) ↔ ∀ y, IsUnit (1 + y * x)`.  The reverse inclusion is
  **false** in general (see `not_MP10_P6`, `not_MP10_P21`, `not_MP10_P22` for Kaplansky's
  primitive ring with centre `ℤ_(p)`); it *does* hold when `R ⧸ J(R)` is **simple**
  (`Center.jacobson_center_eq_jacCenter_of_isSimpleRing`, since the centre is then local), and
  that is what drives `P28`/`P29`/`P30`.  Note it is **not** available from semisimplicity of
  `R ⧸ J(R)` alone: a unit-closed subring of a finite product of fields can perfectly well have a
  nonzero radical (`ℤ_(p) ↪ ℚ × 𝔽_p`, `a ↦ (a, a mod p)`, is unit-closed).
* **Camps–Dicks**: if `R ⧸ J(R)` is semisimple then so is `Z(R) ⧸ J(Z(R))`
  (`Center.isSemisimpleRing_quotient_jacobson_center`) — R. Camps and W. Dicks, *On semilocal
  rings*, Israel J. Math. **81** (1993) 203–211.  The proof here is self-contained and does not go
  through their `d`-function characterisation: the image of `Z(R)` in `Z(R ⧸ J(R))` is a
  unit-closed subring of a *finite product of fields*, so the non-units of `Z(R)` are the union of
  the finitely many contractions of the maximal ideals upstairs, and **prime avoidance** forces
  every maximal ideal of `Z(R)` to be one of them.
-/

@[expose] public section

universe u

namespace DartLean



namespace Center

variable {R : Type u} [Ring R]

/-- **A central unit of `R` is a unit of the centre.**  The inverse of a central unit is central
(conjugate `u * g = g * u` by `u⁻¹` on both sides), so it lies in `Z(R)` too. -/
theorem isUnit_of_isUnit_val {z : Subring.center R} (h : IsUnit (z : R)) : IsUnit z := by
  obtain ⟨u, hu⟩ := h
  have hcomm : ∀ g : R, g * (↑u⁻¹ : R) = (↑u⁻¹ : R) * g := by
    intro g
    have h1 : (u : R) * g = g * (u : R) := by
      rw [hu]; exact (Subring.mem_center_iff.mp z.property g).symm
    have h2 : (↑u⁻¹ : R) * ((u : R) * g) * (↑u⁻¹ : R)
        = (↑u⁻¹ : R) * (g * (u : R)) * (↑u⁻¹ : R) := by rw [h1]
    simpa [mul_assoc] using h2
  have hinv : (↑u⁻¹ : R) ∈ Subring.center R := Subring.mem_center_iff.mpr hcomm
  exact ⟨⟨z, ⟨(↑u⁻¹ : R), hinv⟩, Subtype.ext (by simp [← hu]),
    Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- The contraction `Z(R) ∩ J(R)` of the Jacobson radical to the centre. -/
def jacCenter (R : Type u) [Ring R] : Ideal (Subring.center R) :=
  Ideal.comap (Subring.center R).subtype (Ring.jacobson R)

@[simp]
theorem mem_jacCenter {z : Subring.center R} :
    z ∈ jacCenter R ↔ (z : R) ∈ Ring.jacobson R := Iff.rfl

/-- **`Z(R) ∩ J(R) ⊆ J(Z(R))`.**  If `z` is central and lies in `J(R)`, then `1 + y * z` is a
central unit of `R` for every central `y`, hence a unit of `Z(R)`. -/
theorem jacCenter_le_jacobson : jacCenter R ≤ Ring.jacobson (Subring.center R) := by
  intro z hz
  rw [mem_jacCenter] at hz
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine isUnit_of_isUnit_val (z := 1 + y * z) ?_
  have : IsUnit ((1 : R) + (y : R) * (z : R)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz (y : R)
  simpa using this

/-- If a central `z` has a right inverse *modulo* `J(R)`, then it is already a unit of `Z(R)`. -/
theorem isUnit_of_mul_sub_one_mem_jacobson {z : Subring.center R} {w : R}
    (h : (z : R) * w - 1 ∈ Ring.jacobson R) : IsUnit z := by
  have hj : (1 : R) - (z : R) * w ∈ Ring.jacobson R := by
    simpa using (Ring.jacobson R).neg_mem h
  have hu : IsUnit ((z : R) * w) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-1)
    simpa using this
  obtain ⟨u, hu⟩ := hu
  refine isUnit_of_isUnit_val (z := z) ?_
  refine ⟨⟨(z : R), w * (↑u⁻¹ : R), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, ← hu]; simp
  · have hcen : ∀ g : R, g * (z : R) = (z : R) * g := fun g => Subring.mem_center_iff.mp
      z.property g
    rw [mul_assoc, hcen, ← mul_assoc, hcen, ← hu]
    simp

/-- The ring hom `Z(R) → Z(R ⧸ J(R))` induced by the quotient map. -/
def toCenterQuot (R : Type u) [Ring R] :
    Subring.center R →+* Subring.center (R ⧸ Ring.jacobson R) where
  toFun z := ⟨Ideal.Quotient.mk _ (z : R), by
    rw [Subring.mem_center_iff]
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp z.property y]⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp]
theorem coe_toCenterQuot (z : Subring.center R) :
    ((toCenterQuot R z : Subring.center (R ⧸ Ring.jacobson R)) : R ⧸ Ring.jacobson R)
      = Ideal.Quotient.mk _ (z : R) := rfl

/-- The kernel of `Z(R) → Z(R ⧸ J(R))` is the contraction `Z(R) ∩ J(R)`. -/
theorem ker_toCenterQuot : RingHom.ker (toCenterQuot R) = jacCenter R := by
  ext z
  simp only [RingHom.mem_ker, mem_jacCenter]
  constructor
  · intro h
    have : Ideal.Quotient.mk (Ring.jacobson R) (z : R) = 0 := congrArg Subtype.val h
    rwa [Ideal.Quotient.eq_zero_iff_mem] at this
  · intro h
    exact Subtype.ext (by simpa [Ideal.Quotient.eq_zero_iff_mem] using h)

/-- **Unit-closedness of the image**: if the image of a central `z` is a unit of `Z(R ⧸ J(R))`,
then `z` is already a unit of `Z(R)`. -/
theorem isUnit_of_isUnit_toCenterQuot {z : Subring.center R}
    (h : IsUnit (toCenterQuot R z)) : IsUnit z := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((↑(v⁻¹ : (Subring.center (R ⧸ Ring.jacobson
    R))ˣ) :
    Subring.center (R ⧸ Ring.jacobson R)) : R ⧸ Ring.jacobson R)
  refine isUnit_of_mul_sub_one_mem_jacobson (z := z) (w := w) ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have : Ideal.Quotient.mk (Ring.jacobson R) ((z : R) * w) = 1 := by
    rw [map_mul, hw, ← coe_toCenterQuot z, ← hv]
    exact congrArg Subtype.val (v.mul_inv)
  simp [this]

/-- An element of the centre lying in `J(R)` is a non-unit (of the centre). -/
theorem not_isUnit_of_val_mem_jacobson [Nontrivial R] {z : Subring.center R}
    (hz : (z : R) ∈ Ring.jacobson R) : ¬ IsUnit z := by
  intro hu
  obtain ⟨u, hu'⟩ := hu.map (Subring.center R).subtype
  have h1 : (1 : R) ∈ Ring.jacobson R := by
    have := (Ring.jacobson R).mul_mem_right (↑u⁻¹ : R) hz
    rwa [show (z : R) = (u : R) from hu'.symm, ← Units.val_mul, mul_inv_cancel,
      Units.val_one] at this
  exact absurd ((Ideal.eq_top_iff_one _).mpr h1) (ne_of_lt (Ring.jacobson_lt_top R))

private theorem comap_pow_le {A B : Type u} [CommRing A] [Ring B] (f : A →+* B) (I : Ideal B) :
    ∀ n : ℕ, (Ideal.comap f I) ^ n ≤ Ideal.comap f (I ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Submodule.pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    rw [Ideal.mem_comap, map_mul, Submodule.pow_succ]
    exact Ideal.mul_mem_mul (comap_pow_le f I n ha) hb

/-- If `J(R)` is nilpotent then so is its contraction `Z(R) ∩ J(R)` to the centre. -/
theorem isNilpotent_jacCenter (h : IsNilpotent (Ring.jacobson R)) :
    IsNilpotent (jacCenter R) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, le_antisymm ?_ bot_le⟩
  intro z hz
  have := comap_pow_le (Subring.center R).subtype (Ring.jacobson R) n hz
  rw [hn, Ideal.mem_comap] at this
  exact Submodule.mem_bot _ |>.mpr (Subtype.ext (Ideal.mem_bot.mp this))

/-! ### The simple case: `R ⧸ J(R)` simple ⟹ `Z(R)` local -/

/-- If `R ⧸ J(R)` is **simple**, a central element outside `J(R)` is a unit of `Z(R)`: its image
is a nonzero element of the *field* `Z(R ⧸ J(R))` (`IsSimpleRing.isField_center`), so it has an
inverse there, which lifts to a right inverse modulo `J(R)`. -/
theorem isUnit_of_val_notMem_jacobson (h : IsSimpleRing (R ⧸ Ring.jacobson R))
    {z : Subring.center R} (hz : (z : R) ∉ Ring.jacobson R) : IsUnit z := by
  have := h
  have hne : toCenterQuot R z ≠ 0 := by
    intro he
    have hk : z ∈ RingHom.ker (toCenterQuot R) := RingHom.mem_ker.mpr he
    rw [ker_toCenterQuot, mem_jacCenter] at hk
    exact hz hk
  have hfield : IsField (Subring.center (R ⧸ Ring.jacobson R)) := IsSimpleRing.isField_center _
  obtain ⟨v, hv⟩ := hfield.mul_inv_cancel hne
  exact isUnit_of_isUnit_toCenterQuot ⟨⟨_, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩

/-- **The centre of a ring with simple `R ⧸ J(R)` is local**, with maximal ideal `Z(R) ∩ J(R)`.
(For `R` itself local this is the repo's `MP10_P23`; the present statement covers all of DART's
"top simple" family `P28`/`P29`/`P30`.) -/
theorem isLocalRing_center_of_isSimpleRing_quotient
    (h : IsSimpleRing (R ⧸ Ring.jacobson R)) : IsLocalRing (Subring.center R) := by
  have := h
  have : Nontrivial R := (Ideal.Quotient.mk (Ring.jacobson R)).domain_nontrivial
  have : Nontrivial (Subring.center R) := inferInstance
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff] at ha hb ⊢
  have ha' : (a : R) ∈ Ring.jacobson R := by
    by_contra hc; exact ha (isUnit_of_val_notMem_jacobson h hc)
  have hb' : (b : R) ∈ Ring.jacobson R := by
    by_contra hc; exact hb (isUnit_of_val_notMem_jacobson h hc)
  refine not_isUnit_of_val_mem_jacobson ?_
  simpa using (Ring.jacobson R).add_mem ha' hb'

/-- With `R ⧸ J(R)` simple, `J(Z(R)) = Z(R) ∩ J(R)`. -/
theorem jacobson_center_eq_jacCenter_of_isSimpleRing
    (h : IsSimpleRing (R ⧸ Ring.jacobson R)) :
    Ring.jacobson (Subring.center R) = jacCenter R := by
  have := h
  have : Nontrivial R := (Ideal.Quotient.mk (Ring.jacobson R)).domain_nontrivial
  have hloc := isLocalRing_center_of_isSimpleRing_quotient h
  refine le_antisymm ?_ jacCenter_le_jacobson
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  intro z hz
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
  rw [mem_jacCenter]
  by_contra hc
  exact hz (isUnit_of_val_notMem_jacobson h hc)

/-- For a commutative **local** ring, `A ⧸ J(A)` is the residue field. -/
def quotJacobsonEquivResidue (A : Type u) [CommRing A] [IsLocalRing A] :
    (A ⧸ Ring.jacobson A) ≃+* IsLocalRing.ResidueField A :=
  Ideal.quotEquivOfEq (IsLocalRing.ringJacobson_eq_maximalIdeal A)

/-! ### The semisimple case: Camps–Dicks -/

/-- **A commutative ring with only finitely many maximal ideals is semilocal**: `J = ⋂ 𝔪ᵢ` and the
Chinese remainder theorem makes `A ⧸ J` a finite product of fields. -/
theorem isSemisimpleRing_quotient_jacobson_of_finite_maximal (A : Type u) [CommRing A]
    (hfin : {I : Ideal A | I.IsMaximal}.Finite) :
    IsSemisimpleRing (A ⧸ Ring.jacobson A) := by
  classical
  have : Finite {I : Ideal A // I.IsMaximal} := hfin.to_subtype
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun i : {I : Ideal A // I.IsMaximal} => (i : Ideal A))) := by
    intro i j hij
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne i.property j.property (fun hc => hij (Subtype.ext hc)))
  have hJ : Ring.jacobson A = ⨅ (i : {I : Ideal A // I.IsMaximal}), (i : Ideal A) := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_eq_iInf' _
  have hfield : ∀ i : {I : Ideal A // I.IsMaximal}, IsSemisimpleRing (A ⧸ (i : Ideal A)) := by
    intro i
    have hi : (i : Ideal A).IsMaximal := i.property
    let _fld : Field (A ⧸ (i : Ideal A)) := Ideal.Quotient.field _
    exact inferInstance
  have hpi : IsSemisimpleRing (∀ i : {I : Ideal A // I.IsMaximal}, A ⧸ (i : Ideal A)) :=
    inferInstance
  have e := Ideal.quotientInfRingEquivPiQuotient
    (fun i : {I : Ideal A // I.IsMaximal} => (i : Ideal A)) hcop
  have h1 : IsSemisimpleRing (A ⧸ ⨅ (i : {I : Ideal A // I.IsMaximal}), (i : Ideal A)) :=
    RingEquiv.isSemisimpleRing e.symm
  exact RingEquiv.isSemisimpleRing (Ideal.quotEquivOfEq hJ).symm

/-- **Camps–Dicks: the centre of a semilocal ring is semilocal.**  R. Camps and W. Dicks, *On
semilocal rings*, Israel J. Math. **81** (1993) 203–211.

The proof: `Z(R)` maps to `C := Z(R ⧸ J(R))`, which is semisimple (`MP10_P5`), hence Artinian,
hence has only finitely many maximal ideals.  A central element whose image is a unit of `C` is a
unit of `Z(R)` (`isUnit_of_isUnit_toCenterQuot`), so every non-unit of `Z(R)` lies in one of the
finitely many contracted ideals `g⁻¹(𝔫ᵢ)`, each of which is prime.  **Prime avoidance** then forces
every maximal ideal of `Z(R)` to *be* one of the `g⁻¹(𝔫ᵢ)`, so `Z(R)` has finitely many maximal
ideals and the previous lemma applies. -/
theorem isSemisimpleRing_quotient_jacobson_center
    (h : IsSemisimpleRing (R ⧸ Ring.jacobson R)) :
    IsSemisimpleRing (Subring.center R ⧸ Ring.jacobson (Subring.center R)) := by
  classical
  have := h
  have hC : IsSemisimpleRing (Subring.center (R ⧸ Ring.jacobson R)) := MP10_P5 h
  have : IsArtinianRing (Subring.center (R ⧸ Ring.jacobson R)) := inferInstance
  have hfinC : {I : Ideal (Subring.center (R ⧸ Ring.jacobson R)) | I.IsMaximal}.Finite :=
    IsArtinianRing.setOfPred_isMaximal_finite _
  -- every maximal ideal of the centre is the contraction of a maximal ideal upstairs
  have key : {I : Ideal (Subring.center R) | I.IsMaximal} ⊆
      (fun 𝔫 => Ideal.comap (toCenterQuot R) 𝔫) ''
        {I : Ideal (Subring.center (R ⧸ Ring.jacobson R)) | I.IsMaximal} := by
    intro 𝔪 h𝔪
    have h𝔪' : 𝔪.IsMaximal := h𝔪
    have hsub : (𝔪 : Set (Subring.center R)) ⊆
        ⋃ 𝔫 ∈ (hfinC.toFinset : Set (Ideal (Subring.center (R ⧸ Ring.jacobson R)))),
          (Ideal.comap (toCenterQuot R) 𝔫 : Set (Subring.center R)) := by
      intro z hz
      have hzu : ¬ IsUnit z := fun hu => h𝔪'.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
      have : ¬ IsUnit (toCenterQuot R z) := fun hu => hzu (isUnit_of_isUnit_toCenterQuot hu)
      obtain ⟨𝔫, h𝔫, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr this)
      exact Set.mem_biUnion (by simpa using h𝔫) hmem
    obtain ⟨𝔫, h𝔫s, hle⟩ := (Ideal.subset_union_prime (s := hfinC.toFinset)
      (f := fun 𝔫 => Ideal.comap (toCenterQuot R) 𝔫) ⊥ ⊥
      (fun i hi _ _ => by
        have : i.IsMaximal := by simpa using (hfinC.mem_toFinset.mp hi)
        exact Ideal.comap_isPrime _ _)).mp hsub
    refine ⟨𝔫, by simpa using hfinC.mem_toFinset.mp h𝔫s, ?_⟩
    have hne : Ideal.comap (toCenterQuot R) 𝔫 ≠ ⊤ := by
      intro hc
      have h1 : (1 : Subring.center R) ∈ Ideal.comap (toCenterQuot R) 𝔫 := hc ▸ trivial
      rw [Ideal.mem_comap, map_one] at h1
      have : 𝔫.IsMaximal := by simpa using hfinC.mem_toFinset.mp h𝔫s
      exact this.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    exact (h𝔪'.eq_of_le hne hle).symm
  exact isSemisimpleRing_quotient_jacobson_of_finite_maximal _
    ((hfinC.image _).subset key)

end Center

end DartLean
