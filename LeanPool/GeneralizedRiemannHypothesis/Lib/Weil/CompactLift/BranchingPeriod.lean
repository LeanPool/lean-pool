/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.JetRename
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.AlgebraicForms
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.DatumLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta lift for a definite unitary pair as a class sum on algebraic modular forms (known
result; see Lib.Weil.CompactLift.RallisFormula).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Matrix of jets is an equivariant kernel for definite unitary theta lifts. Restriction
period of algebraic forms as class sum through the unique branching map. -/

@[expose] public section

namespace GRH

noncomputable section

open NumberField Matrix MvPolynomial Space Finset GeneralLinearGroup G Fintype Subgroup

/-- The ranks satisfy |n| < |n′|, κ has no column of height strictly between them, and e_τ =
eb_τ + κ_τ(|n|), with κ_τ(h) the number of columns of height h at τ. -/
def IsLiftWeight {Φ} n n' [Fintype n] [Fintype n'] κ (eb e : Φ → ℤ) :=
  FitsRanks n n' κ ∧ card n < card n' ∧ e = fun τ ↦ eb τ + κ τ (card n)

variable {E n n'} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype n'] {s s'} {κ : InfinitePlace E → _} {eb e} (hκ : IsLiftWeight n n' κ eb e) (c)
  (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) (V : Space E n s) (T : Space E n' s') (a b :
  AutChar E) (z ea x y) (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

/-- The bilinear map (A, ξ) ↦ Aᵀ S_κ(z) ξ, with values polynomials in the entries of the n′ × n
matrices z_τ. -/
def schurCoeffPoly := C ∘ A ⬝ᵥ schur κ (fun τ ↦ of fun b c ↦ X (τ, b, c)) *ᵥ C ∘ ξ

/-- The finite Heisenberg operator `Space.finHeisOp` of x, restricted to the finite part 𝒲_f of
𝒮(V). -/
@[simps! apply_coe] def Space.heisFinPart : Module.End ℂ V.finitePart := .restrict _ fun _ ↦
  finHeisOp_mem_finitePart x

/-- The representation of pairs (g, h) of finite adelic unitary elements on the finite part 𝒲_f
of Hom(V,T), by restriction of `pairWeil` with characters a, b. -/
@[simps! apply_apply_coe] def pairWeilFinite := MonoidHom.mk (N :=
  Module.End ℂ (V.hom T).finitePart) ⟨fun p ↦
  .restrict (pairWeil V T a b ((1, Prod.fst p), 1, p.2)) fun _ ↦ (finitePart _).smul_mem _ ∘ by
  rw [onHom_fin]; apply omega_mem_finitePart, by ext; simp⟩ (by intros; ext; simp [rep_apply_apply])

variable (n n' κ e) in
/-- An abstract theta kernel: a smooth representation ω of G × G' on data S and a linear map
from S to Hom(V, V') equivariant for the rational points Γ × Γ'. -/
structure Kernel (K : Subgroup (Gf E n)) S [AddCommGroup S] [Module ℂ S] where
  /-- The product of the two finite adelic groups acts on the kernel data. -/
  ω : Representation ℂ (Gf E n × Gf E n') S
  /-- The linear map from kernel data to the map between the weight spaces. -/
  jetMatrix : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ
  equivariant γ δ Φ v : jetMatrix (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace ..).weightRep κ e γ
    v) = (stdSpace ..).weightRep κ ea δ (jetMatrix Φ v)
  isOpen_stab Φ : (rightStab (ω · Φ)).IsOpen

variable {a b ea K S} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

omit [WeilData E] in
@[local simp] lemma Kernel.ω_ω p q Φ : k.ω p (k.ω q Φ) = k.ω (p * q) Φ := by simp

omit [WeilData E] in
/-- For a datum Φ, a smooth form φ and h in G', the integrand g ↦ jetMatrix(ω(g,h)Φ)(φ(g)) of the
theta lift is left invariant under the rational points and has open stabiliser
under right translation. -/
@[simp] lemma Kernel.integrand_mem_smoothInvariants Φ (φ : AlgForm n κ e) h : (fun g ↦
  k.jetMatrix (k.ω (g, h) Φ) (φ.val g)) ∈ smoothInvariants stdRatPoints := by
  refine ⟨fun _ ⟨γ, e⟩ g ↦ by simpa [← e, φ.property.2 _] using k.equivariant γ 1 (k.ω (g, h) Φ) _,
      ?_⟩
  have rightOpen : IsOpen (↑(rightStab φ.val) : Set (Gf E n)) := by
    have smooth := φ.property.1
    change IsOpen (↑(rightStab φ.val) : Set (Gf E n)) at smooth
    exact smooth
  exact (rightStab φ.val ⊓ comap (.inl ..) (rightStab (k.ω · Φ))).isOpen_mono
    (fun _ ↦ by simp_all [-map_mul]) (rightOpen.and ((k.isOpen_stab Φ).preimage (.prodMk_left 1)))

variable [IsLevel K]

/-- The theta lift with datum Φ: φ goes to the smooth form h ↦ ∫ jetMatrix(ω(g,h)Φ)(φ(g)) dg over
Γ\G, Γ the rational points, with vol K = 1. -/
def Kernel.lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  apply LinearMap.mk₂ ℂ fun Φ φ ↦ ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦
    k.jetMatrix (k.ω (g, h) Φ) (φ.val g),
        (comap (.inr ..) (rightStab (k.ω · Φ))).isOpen_mono (fun _ ↦
    (by simp [← · ⟨_, ·⟩])) ((k.isOpen_stab Φ).preimage (.prodMk_right 1)),
        fun γ h ↦ map_classIntegral
    (weightRep _ _ _ γ).toAddMonoidHom 1 (o := by simp [← k.equivariant 1])⟩ <;> intros <;> ext :
    2
  · simp only [map_add, LinearMap.add_apply, ← Pi.add_def, integrand_mem_smoothInvariants,
      classIntegral_add, Submodule.coe_add, Pi.add_apply]
  · simp only [map_smul, LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply]
    exact map_classIntegral (DistribSMul.toAddMonoidHom _ _) 1
  · simp only [Submodule.coe_add, Pi.add_apply, map_add, ← Pi.add_def,
      integrand_mem_smoothInvariants, classIntegral_add]
  · simp only [SetLike.val_smul, Pi.smul_apply, map_smul]
    exact map_classIntegral (DistribSMul.toAddMonoidHom _ _) 1

omit [WeilData E] in
/-- Equivariance of the theta lift: the lift with datum ω(a,b)Φ of the right translate of φ by a
is the right translate by b of the lift of φ with datum Φ. -/
lemma Kernel.lift_equivariant a b Φ φ : k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) =
    algFormRep _ _ b (k.lift Φ φ) := by ext : 2; exact map_classIntegral (.id _) a

lemma coe_map_conj_inv_eq_transpose (u : @USign n _ 1) : (u.val⁻¹.map (starRingEnd ℂ)).val = uᵀ :=
  by erw [val_map_apply, U.coe_inv] <;> aesop

omit [WeilData E] in
lemma dotProduct_schurJet_mulVec F : A ⬝ᵥ schurJet κ F *ᵥ ξ = jet ℂ (schurCoeffPoly A ξ) F := by
  simp [schurCoeffPoly, schurJet, entrywise, C_mul', mul_comm]

include hκ

omit [WeilData E] in
lemma map_schurJet {R S} [CommRing R] [CommRing S] (i' : WeylIndex n' κ) (i : WeylIndex n κ) (φ :
  R →+* S) F :
  φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i := by simp [schurJet, map_jet, map_schur hκ.1]

omit [WeilData E] in
lemma eval_schurCoeffPoly z (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
  eval z (schurCoeffPoly A ξ) = A ⬝ᵥ schur κ (fun τ ↦
  of (z ⟨τ, ·, ·⟩)) *ᵥ ξ := by simp [schurCoeffPoly, entrywise, map_schur hκ.1]

omit [WeilData E] in
/-- For definite signs and κ satisfying `IsLiftWeight`, the real Weil representation of weights ea,
eb at (x,y) sends the Fock vector of Aᵀ S_κ(z) ξ to that with A·conjWeylMatrix(y⁻¹) (twist ea) and
conjWeylRep(x)ξ (twist eb + `schurDetExp`) in place of A, ξ. -/
lemma realPairWeil_schurCoeffPoly {ea} x y (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
  realPairWeil (s := 1) (s' := 1) ea eb (x, y)
  (schurCoeffPoly A ξ) = schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ e x ξ) := by
  obtain ⟨x, rfl⟩ := inv_surjective x
  obtain ⟨h, l, rfl⟩ := id hκ
  have entry (w : InfinitePlace E × n' × n → ℂ) (τ : InfinitePlace E) :
      (of fun (b : n') (c : n) ↦ ∑ i : n', ∑ j : n, (y τ).val.val i b *
          ((x τ).val.val c j * w (τ, i, j))) =
        (y τ).val.valᵀ * ((of fun (b : n') (c : n) ↦ w (τ, b, c)) * (x τ).val.valᵀ) := by
    apply Matrix.ext
    intro b c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  ext w
  simp [-smul_mulVec, realPairWeil_polyVector, ↓aeval_def, ← eval_assoc, eval_schurCoeffPoly hκ,
    conjWeylRep, weylRep, -map_inv, mul_smul, coe_map_conj_inv_eq_transpose,
    Units.smul_def, -val_map_apply, _root_.zpow_add, -det_transpose,
    -map_smul, h, dotProduct_mulVec, ← by simpa [schurDetExp, l] using schur_mul_right h (R := ℂ)]
  simp only [det_transpose, vecMul_smul, smul_dotProduct, smul_eq_mul, fieldEq, entry]

lemma schurJet_jetSeries_eq_smul : schurJet κ (jetSeries _ c f) =
  c ^ boxes κ (card n') • schurJet κ (jetSeries _ 1 f) := by
  ext
  simp only [schurJet, LinearMap.flip_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mapMatrixLinear_apply, LinearMap.mapMatrix_apply, map_apply, jet_jetSeries_eq_theta,
    ← C_mul', map_schur hκ.1, of_apply, aeval_X, θ_apply,
    Matrix.smul_apply, one_smul, aeval_X_left, AlgHom.coe_id, id_eq, smul_eq_mul]
  erw [schur_smul hκ.1, prod_pow_eq_pow_sum]
  simp [C_eq_smul_one, smul_pow]; tauto

seal Finset.univ Finset.sum Finset.prod in
/-- The theta kernel of the definite pair I_n, I_{n′}: finite data 𝒲_f with action `pairWeilFinite`,
each f giving the matrix of jets of T_c f along S_κ. -/
def thetaKernel {ψ ψ'} (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') K :=
  (⟨pairWeilFinite (stdSpace ..) (stdSpace ..) a b,
  toLin'.toLinearMap ∘ₗ schurJet κ ∘ₗ jetSeries _ c ∘ₗ (finitePart _).subtype, fun γ γ' f ↦ by
  simp [
  weightRep, conjWeylRep, ← dotProduct_eq_iff, @pairWeil_integrated_all E, embFin,
  schurJet_jetSeries_eq_smul hκ c, dotProduct_comm, dotProduct_mulVec, ↓dotProduct_schurJet_mulVec,
  realPairWeil_schurCoeffPoly hκ, aeval_X_left_apply, -mulVec_mulVec, ← map_mul,
  ← by simpa using fun w ↦ pairWeil_of_mem_Gamma _ _ a b ⟨γ, rfl⟩ ⟨γ', rfl⟩ (integrated _ w f) 0],
  (exists_level_pairWeil a b ·.property |>.elim fun K ⟨K', _⟩ ↦ isOpen_mono (by simp_all [LE.le,
                                                                                  mem_prod,
  Subtype.ext_iff]) (K.prod K').isOpen')⟩ : Kernel n n' κ e ea K _)

omit hκ

open MeasureTheory
variable {E ι'' X : Type} [Field E] [CMType E] [Fintype ι''] [Fintype X]

private lemma isAutomorphic_algFormCoeff_blockEmb
    {σ : ι'' ⊕ Unit ≃ X} (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι'' → ℤˣ) ⊕ᵥ 1)
    {κ e} (ψ : AlgForm X κ e) t (u : Gf E Unit) :
    (stdSpace E ι'').IsAutomorphic (fun h ↦ algFormCoeff 1 t ψ (G.blockEmb hσ (h, 1, u))) := by
  let j : G E (1 : ι'' → ℤˣ) × G E (1 : Unit → ℤˣ) →* G E (1 : X → ℤˣ) :=
    G.blockEmb hσ
  obtain ⟨_, rational, K', right⟩ := (stdSpace ..).isAutomorphic_algFormCoeff ψ
  refine ⟨by fun_prop, ?_, K'.comap ((U.block σ).comp (.inl ..))
    (by fun_prop : Continuous (j ⟨⟨1, ·⟩, 1⟩ |>.2)), ?_⟩
  · intro γ h g
    change (algFormCoeff 1 t) ψ (j (γ * g, 1, u)) = (algFormCoeff 1 t) ψ (j (g, 1, u))
    exact .trans (by simp [← map_mul]) (rational (j (γ, 1)) (by simpa [j]) _)
  · intro k hk g
    change (algFormCoeff 1 t) ψ (j (g * (1, k), 1, u)) = (algFormCoeff 1 t) ψ (j (g, 1, u))
    exact .trans (by erw [← (Prod.mk.inj j.map_one).1, ← j.map_mul _ (k, 1)]; simp)
      (right _ hk _)

private lemma continuous_branching_weight {ι : Type} [Fintype ι] {κ e}
    {s : ι → ℤˣ} :
    Continuous fun x : GInf E s ↦ conjWeylMatrix κ e x := by
  classical
  apply continuous_matrix
  intro i j
  convert (_root_.continuous_apply i).comp (continuous_conjWeylRep (κ := κ) (e := e) (s := s)
      (Pi.single j 1)) using 1
  funext x
  simp only [Function.comp_apply, conjWeylRep, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.coe_mk,
    AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Matrix.toLinAlgEquiv'_apply,
    mulVec_single_one, Matrix.col_apply]

private lemma exists_branching_mean {κ e κ₀ e₀} {σ : ι'' ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = (1 : ι'' → ℤˣ) ⊕ᵥ 1)
    {A : Matrix (WeylIndex ι'' κ₀) (WeylIndex X κ) ℂ}
    (hA : SpansBranchingMaps (fun _ : InfinitePlace E ↦ σ) e₀ e A)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (c : WeylIndex ι'' κ₀ → ℂ) :
    let j : G E (1 : ι'' → ℤˣ) × G E (1 : Unit → ℤˣ) →* G E (1 : X → ℤˣ) :=
      G.blockEmb hσ
    ∃ C : ℂ, ∀ L : Matrix (WeylIndex ι'' κ₀) (WeylIndex X κ) ℂ →ₗ[ℂ] ℂ,
      (∫ x : GInf E (1 : ι'' → ℤˣ),
        L (conjWeylMatrix κ₀ e₀ x * (t.smulRight c).toMatrix' *
          conjWeylMatrix κ e (j ((x⁻¹, 1), 1)).1)) = L (C • A) := by
  intro j
  have continuousBlock : Continuous fun x : GInf E (1 : ι'' → ℤˣ) ↦ (j ((x, 1), 1)).1 := by
    fun_prop
  have continuousSource : Continuous fun x : GInf E (1 : ι'' → ℤˣ) ↦
      conjWeylMatrix κ₀ e₀ x := continuous_branching_weight
  have continuousTarget : Continuous fun x : GInf E (1 : ι'' → ℤˣ) ↦
      conjWeylMatrix κ e (j ((x⁻¹, 1), 1)).1 :=
    (continuous_branching_weight.comp continuousBlock).comp continuous_inv
  have ⟨B, hB, hI⟩ := exists_intertwining_mean volume (conjWeylMatrix κ₀ e₀)
    ((conjWeylMatrix κ e).comp (.comp (.fst ..)
    (j.comp (.prod (.inl ..) 1)))) (t.smulRight c).toMatrix'
    ((continuousSource.matrix_mul continuous_const).matrix_mul continuousTarget)
  obtain ⟨C, hC⟩ := hA B fun g hg ↦ ⟨_, by simp [← Matrix.ext_iff, ← G.mat_fst, j, G.blockEmb,
    PolyRep.blockScalar, reindex_equiv σ]; simp, (hB fun w ↦ ⟨(g
    w).map (starRingEnd _), by simpa [U] using! congr($(hg w)ᵀᴴ)⟩).trans
    (by simp only [MonoidHom.coe_comp, Function.comp_apply]; congr; bound)⟩
  refine ⟨C, fun L ↦ ?_⟩
  simpa [hC] using hI L

/-- Let V be standard and A satisfy `SpansBranchingMaps`. For t, c there is C such that, for smooth
ψ, automorphic Φ(x,g) = L_g(x·c) and open K ≤ K₀, ∫ Φ(h) ψ_t(diag(h,u)) dh is C/[K₀:K] times
the integral, for vol K = 1, of L_h(Aψ(diag(h,u))). -/
lemma integral_algFormCoeff_blockEmb {κ e κ₀ e₀ s} (V : Space E ι'' s) [i : V.IsStd] {σ} hσ {A}
  (hA : SpansBranchingMaps (fun _ ↦ σ) e₀ e A) t c : let j := G.blockEmb (s₂ := 1) (e := σ) hσ; ∃ C,
    ∀ (ψ : AlgForm X κ e) Φ u (L : _ → _ →ₗ[ℂ] ℂ) K [IsLevel K], V.IsAutomorphic Φ → (∀ x g, Φ (x,
    g) = L g (conjWeylRep κ₀ e₀ x c)) → ∫ h, Φ h * algFormCoeff 1 t ψ (j (h, 1, u)) ∂V.quotMeasure =
    C / K.relIndex (Kf ..) * classIntegral (stdSpace ..).embFin.range K fun h ↦
    L h (A *ᵥ ψ.val (j ((1, h), 1, u)).2) := by
  induction i; intro j
  obtain ⟨C, hI⟩ := exists_branching_mean hσ hA t c
  use C
  introv h0 hΦ H
  rw [integral_eq_classIntegral_of_isLevel
    (hΦ.map₂ (isAutomorphic_algFormCoeff_blockEmb hσ ψ t u) (· * ·)) h0,
    eq_comm, div_eq_inv_mul, mul_assoc, ← classIntegral_const_mul]
  congr!
  simpa [*, mul_comm] using! (hI (L _ ∘ₗ Matrix.toLin'.toLinearMap.flip _)).symm

end

end GRH
