/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.BaseLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers (known
result; see Lib.LocalGL.TaylorWiles.AuxPlaceOperators).

This file: Algebra of scalar systems preserving integral forms, its action and closedness. -/

@[expose] public section

namespace GRH

open Gf LinearMap Module Submodule

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  {n} [Fintype n] {V κ c} {D : BaseLevel (n := n) V κ c} {J} [Finite J] {L : J →
  FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

namespace BaseLevel

instance : FiniteDimensional ℂ (D.formsOfLevel L) := have ⟨_, χ, o, H⟩ := D.exists_level
  .of_fg ((Finite.iff_fg.1 (V.finite_formTranslation_levelSpace κ (o.and isOpen_levelOf)
    (χ.comp (Subgroup.inclusion (inf_le_left (b := levelOf L ⊥)))))).of_le fun f h ⟨k,
    a⟩ ↦ congr(V.formTranslation κ $(k.ext (k := componentOn n D.S k
    * componentOn n (.conjClosure D.S)ᶜ k) (by simp; grind)) f).trans (.trans (by aesop) (H h.1 _)))

noncomputable instance : Fintype (D.Eigensystem L) := by
  let vector (x : D.Eigensystem L) : D.formsOfLevel L :=
    ⟨x.property.choose, x.property.choose_spec.1.2⟩
  have independent : LinearIndependent ℂ ((D.formsOfLevel L).subtype ∘ vector) :=
    Isotypic.iSupIndep_val.linearIndependent _ (fun x ↦ x.property.choose_spec.1.1)
      (fun x ↦ x.property.choose_spec.2)
  exact Set.Finite.fintype (LinearIndependent.of_comp _ independent).finite

omit [PadicIso ℓ] in
/-- For finite L, all but finitely many places w satisfy `BaseLevel.IsOffLevel`: w, wBar ∉ S,
w ∤ ℓ, and, if w splits, each isotypic form of level L is spherical at w with the chosen
eigenvalues of its system. -/
lemma eventually_isOffLevel : ∀ᶠ w in .cofinite, D.IsOffLevel (ℓ := ℓ) L w := by
  simpa [IsOffLevel, Set.toFinite, FG.of_finite, fun x : Isotypic V κ ↦ fg_induction (motive :=
    fun U _ ↦ U ≤ x.val → ∀ᶠ w in Filter.cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w))
    (by simp [Isotypic.mem_iff_eventually]) (by simp_all [-Filter.eventually_cofinite]),
    -Filter.eventually_cofinite] using eventually_notMem_star_notMem ..

lemma formsOfLevel_le_levelSpace : D.formsOfLevel L ≤ levelSpace (V.formTranslation κ)
  (Kf .. ⊓ trivialOn n ↑((Set.finite_range L).toFinset ∪ D.S)) := fun _ h ⟨k, _⟩ ↦
  D.repOff_eq_of_mem_trivialOn k (by aesop) ▸ h.2 ⟨k, inf_trivialOn_le_levelOf (by aesop)⟩

/-- For a function t from systems to QBar_ℓ, a chosen endomorphism of the space of forms acting on
the isotypic space of each system x by the scalar ι⁻¹(t(x)). -/
@[irreducible] noncomputable def diagOp : End ℂ (V.forms κ) := DFinsupp.lsum ℕ
    (fun x ↦ ιℓ.symm (t x) • x.val.val.subtype) ∘ₗ (DFinsupp.lsum ℕ (·.val.val.subtype)).leftInverse

omit [Finite J] in
lemma diagOp_apply x {f} (m : f ∈ x.val.val) : diagOp t f =
  ιℓ.symm (t x) • f := by simp [diagOp, by simpa using (leftInverse_apply_of_inj
  (ker_eq_bot.2 Isotypic.iSupIndep_val.dfinsupp_lsum_injective) (.single x ⟨f, m⟩))]

/-- The space `BaseLevel.formsOfLevel` is spanned by its eigenforms: a subspace N containing its
intersection with every isotypic space of level L contains all of it. -/
lemma formsOfLevel_le_of_eigensystem {N} (H : ∀ x : D.Eigensystem L, x.val.val ⊓ D.formsOfLevel L ≤
    N) :
  D.formsOfLevel L ≤ N := (le_span_isSphericalOff _ formsOfLevel_le_levelSpace fun w _ a b _ _ h ↦
  ⟨D.map_mem_Y _ (fun _ ↦ by ext; simp_all [heckeSplit_comm_of_trivialOn]) h.1, fun k ↦ by
  simp_all [mem_Kf_iff.1 (levelOf_le_Kf k.property), ← heckeSplit_comm_of_atPlace_mem,
    levelSpace_le_sphericalAt a b (formsOfLevel_le_levelSpace h)]⟩).trans (span_le.2 fun _ ⟨a, _,
  h⟩ ↦ (exists_isotypic_of_isSphericalOff h).elim (H ⟨·, _, by tauto⟩ ⟨·.1, a⟩))

lemma formEnd_ext {a b : D.FormEnd L} (H : ∀ (x : D.Eigensystem L) y, ↑y ∈ x.val.val → a y =
    b y) : a =
  b := a.ext fun y ↦ by simpa using formsOfLevel_le_of_eigensystem (N :=
  (eqLocus ..).map (formsOfLevel L).subtype) (fun x _ ⟨p, q⟩ ↦ ⟨_, H x ⟨_, q⟩ p, rfl⟩) y.property

/-- The scalar operator of a function on systems preserves `BaseLevel.formsOfLevel`. -/
lemma diagOp_mem_formsOfLevel : ∀ f ∈ D.formsOfLevel L, diagOp t f ∈ D.formsOfLevel L :=
  formsOfLevel_le_of_eigensystem fun x _ ⟨p, q⟩ ↦
    mem_comap.2 (diagOp_apply t x p ▸ smul_mem _ _ q)

/-- Restricted scalar operators are multiplicative in the function on systems. -/
lemma restrict_diagOp_mul (a b : D.Eigensystem L → PadicAlgCl ℓ) :
    ((diagOp (a * b)).restrict (diagOp_mem_formsOfLevel (a * b)) : D.FormEnd L) =
      (diagOp a).restrict (diagOp_mem_formsOfLevel a) *
        (diagOp b).restrict (diagOp_mem_formsOfLevel b) :=
  formEnd_ext fun x f m ↦ by
    ext
    simp [diagOp_apply _ x m, mul_left_comm, mul_assoc]

/-- Restricted scalar operators are linear over O in the function on systems. -/
lemma restrict_diagOp_smul (r : EllAdicIntegers) (a : D.Eigensystem L → PadicAlgCl ℓ) :
    ((diagOp (r • a)).restrict (diagOp_mem_formsOfLevel (r • a)) : D.FormEnd L) =
      r • (diagOp a).restrict (diagOp_mem_formsOfLevel a) :=
  formEnd_ext fun x f m ↦ by
    ext
    simp [diagOp_apply _ x m, ← iota_ell_algebraMap, Algebra.smul_def, mul_assoc]

/-- The O-algebra map sending a function t from systems to QBar_ℓ to the operator on
`BaseLevel.formsOfLevel` L that multiplies forms of the system x by ι⁻¹(t(x)). -/
noncomputable def systemAction : (D.Eigensystem L → PadicAlgCl ℓ) →ₐ[EllAdicIntegers] D.FormEnd
  L := by
  use! fun t ↦ (diagOp t).restrict (diagOp_mem_formsOfLevel t)
  case map_mul' => exact restrict_diagOp_mul
  case map_smul' => exact restrict_diagOp_smul
  all_goals
    intros
    exact formEnd_ext fun x f m ↦ by
      ext
      simp [diagOp_apply _ x m, ← iota_ell_algebraMap, add_mul]

/-- The Hecke algebra: functions t from systems to QBar_ℓ such that scaling the x-component by
ι⁻¹(t(x)), for each system x, keeps integral forms of `BaseLevel.formsOfLevel` integral. -/
noncomputable def heckeAlgebra L := (D.integralEnd (J := J) L).comap systemAction

/-- The O-algebra homomorphism sending t in the Hecke algebra to the lattice-preserving operator
that multiplies forms of the system x by ι⁻¹(t(x)). -/
noncomputable def heckeAction : D.heckeAlgebra L →ₐ[EllAdicIntegers] D.integralEnd L :=
  (systemAction.comp (heckeAlgebra L).val).codRestrict _ (·.property)

/-- The Hecke algebra is closed in the space of QBar_ℓ-valued functions on systems. -/
lemma isClosed_heckeAlgebra :
  IsClosed (SetLike.coe (D.heckeAlgebra L)) := show IsClosed {t | ∀ f _ g _ i, (_ : NNReal) ≤ _} by
  simp only [↓Set.ofPred_forall, mem_comap, LinearMap.coe_restrictScalars, Submodule.subtype_apply,
    systemAction, diagOp, AlgHom.toRingHom_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    coe_restrict_apply, coe_comp, Function.comp_apply, DFinsupp.lsum_apply_apply,
    DFinsupp.sumAddHom_apply, toAddMonoidHom_coe, LinearMap.coe_smul, coe_subtype, Pi.smul_apply,
    ZeroMemClass.coe_zero, smul_zero, implies_true, DFinsupp.sum_eq_sum_fintype,
    DFinsupp.equivFunOnFintype_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Finset.sum_apply, smul_eq_mul, map_sum, map_mul, RingEquiv.apply_symm_apply,
    NormedField.valuation_apply]
  repeat' first | apply isClosed_iInter | apply isClosed_le | fun_prop | intro

end BaseLevel

end GRH
