/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Nilpotent
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Comparison.CrystallineLimit

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Limits of crystalline representations with bounded weights are crystalline (known
result; see Lib.PadicHodge.Limit.LocalLimit).

Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
see Lib.PadicHodge.BlochKato.BlochKato).

This file: Crystalline cocycles modulo p^m: continuity, kernel of reduction, stability under
corestriction. Hodge–Tate projectors of crystalline lattices with bounded weights have rank-free
bounded denominators. -/

@[expose] public section

namespace GRH

noncomputable section

section

open Module Nat crysCocycles PadicInt LinearMap LE DiscreteModule Function  AddSubgroup
  Fint Topology
variable {p} [ThePrime p] {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T]
  [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

variable (T) in
/-- For a natural number m, the Z_p-submodule p^m T of T, the image of multiplication by p^m. -/
abbrev pPowMultiples m := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

/-- For a finite free Z_p-module T, the quotient T/p^mT has (p^m)^d elements, where d is the
rank of T. -/
@[simp] lemma index_pPowMultiples m : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T := by
  erw [index_eq_card, pPowMultiples, range_eq_map, card_congr (QuotSMulTop.equivQuotTensor
    ..).toEquiv, card_congr ((finBasis ..).baseChange _).equivFun.toEquiv, ← ker_toZModPow, card_pi,
    card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv]; simp

/-- A chosen injective homomorphism from Z_p/p^m to the multiplicative group of QBar_p, written
additively. -/
def zmodPowToUnits m : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) := (rootPowHom
  ..).val.comp (Ideal.Quotient.lift _ (toZModPow m) (by simp [← ker_toZModPow])).toAddMonoidHom

lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n} (h : ∀ x,
  p ^ n • f x = 0) x g : f ((cyclotomicGp g).val • x) = unitsRep g (f x) :=
  (map_cycChar_smul f n h x).trans (cycCharMod_eq_iff_unitsRep.1 zmod_eq_natCast_val (h x)).symm

variable (h : IsPotCrys ρ) {S} [CommRing S] {V : DiscreteModule S Γ} {q : T →+ V} {m}

lemma nsmul_zmodPowToUnits x :
  p ^ m • zmodPowToUnits m x = 0 := by simp [← map_nsmul, ↓nsmul_quot_eq_zero]

include hj h

/-- Let j: Γ → G_p be an open embedding and T potentially crystalline, finite free over Z_p. For an
additive map q from T to a group μ with any topology, values killed by p^m, and x in Z_f(T), the map
q∘x is continuous. -/
lemma crysCocycles.continuous_comp [TopologicalSpace μ] (q : T →+ μ) (k : ∀ y, p ^ m • q y = 0)
    {x} (hx : x ∈ crysCocycles ρ) : Continuous (q ∘ x) := (isLocallyConstant_of_eventually_mul
  (nearOne_eq_nhds_one hj ▸ (eventually_eq_pow_smul h hx m).mono
  (by grind [apply_mul hx]))).continuous

variable (e : ∀ g x, q (ρ g x) = V.ρ g (q x)) (k : q.ker = pPowMultiples T m)

/-- For T finite free over Z_p, potentially crystalline, j an open embedding, q: T → V
equivariant with kernel p^m T: the additive map c ↦ q∘c from Z_f(T) to Z¹(V). -/
abbrev IsPotCrys.reducedCocycle (h : IsPotCrys ρ) (hj : IsOpenEmbedding 𝒥.toGp)
    (e : ∀ g x, q (ρ g x) = V.ρ g (q x)) (k : q.ker = pPowMultiples T m) :
    crysCocycles ρ →+ Z1 V.ρ where
  toFun c := ⟨q ∘ c.val, by
    have killed : ∀ t : T, p ^ m • q t = 0 := by
      simpa [le, ← map_nsmul, ← cast_smul_eq_nsmul ℤ_[p]] using k.ge
    refine ⟨continuous_comp hj h q killed c.property, ?_⟩
    intro g g'
    simp [apply_mul c.property, e]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ q.map_zero)
  map_add' a b := Subtype.ext (funext fun g ↦ q.map_add (a.val g) (b.val g))

/-- Let T be finite free over Z_p and potentially crystalline, j an open embedding, q: T → V
additive and equivariant with kernel p^m T. Then the map `IsPotCrys.reducedCocycle` induced by q on
crystalline cocycles has kernel p^m Z_f(T). -/
lemma IsPotCrys.ker_reducedCocycle : (h.reducedCocycle hj e k).ker =
  pPowMultiples _ m := by
  ext ⟨c, hc⟩
  have kernel (g : Γ) : q (c g) = 0 ↔ ∃ y : T, (p ^ m : ℤ_[p]) • y = c g := by
    rw [← q.mem_ker, k]
    rfl
  constructor
  · intro hz
    have pointwise (g : Γ) : q (c g) = 0 :=
      congrFun (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz)) g
    choose b hb using fun g ↦ (kernel g).mp (pointwise g)
    have scalar : (p ^ m : ℤ_[p]) • b = c := funext hb
    have hbmem : b ∈ crysCocycles ρ := of_smul NeZero.out (scalar ▸ hc)
    exact ⟨⟨b, hbmem⟩, Subtype.ext scalar⟩
  · rintro ⟨b, hb⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext g
    change q (c g) = 0
    exact (kernel g).2 ⟨b.val g, congrFun (congrArg Subtype.val hb) g⟩

/-- Let Γ be compact, j an open embedding, T finite free over Z_p and potentially crystalline,
q: T → V onto, equivariant, with kernel p^m T, U ⊂ Γ open. Then q∘Z_f(T) contains the
coboundaries and a corestriction of each cocycle in q∘Z_f(T|U). -/
lemma IsPotCrys.holdsCorestrictions [CompactSpace Γ] (o : Surjective q) {U : OpenSubgroup Γ} (hU :
    IsOpenEmbedding (toGp.comp U.subtype)) :
  V.HoldsCorestrictions U (reducedCocycle (𝒥 := ⟨_, ⟨hU.isOpen_range⟩⟩) (h.comp _) hU
  (e ·) k).range (h.reducedCocycle hj e k).range := by
  obtain ⟨s, sOne, -, sMem⟩ := exists_coset_section U
  have coboundary (x : T) : V.coboundary (q x) ∈ (h.reducedCocycle hj e k).range := by
    refine ⟨⟨fun g : Γ ↦ ρ g x - x, coboundary_mem x⟩, Subtype.ext (funext fun g ↦ ?_)⟩
    change q (ρ g x - x) = V.ρ g (q x) - q x
    rw [map_sub, e]
  refine ⟨o.forall.2 coboundary, ?_⟩
  rintro ⟨y, yCont, yCoc⟩ ⟨⟨z, Y, hY⟩, hz⟩
  let := Fintype.ofFinite (Γ ⧸ (U : Subgroup Γ))
  let u (x : Γ ⧸ (U : Subgroup Γ)) (g : Γ) : (U : Subgroup Γ) :=
    ⟨(s x)⁻¹ * g * s (g⁻¹ • x), sMem x g⟩
  refine ⟨⟨fun g x ↦ V.ρ (s x) (y (u x g)), by fun_prop, fun g g' ↦ ?_⟩, ?_,
    ⟨fun g ↦ ∑ x, ρ (s x) (z (u x g)), ∑ x, tensorAction _ (toGp (s x)) (ρ (s x)) Y,
      fun g ↦ ?_⟩, ?_⟩
  · have cocycle (x : Γ ⧸ (U : Subgroup Γ)) : V.ρ (s x) (y (u x g * u (g⁻¹ • x) g')) =
        V.ρ (s x) (y (u x g) + (V.restrictTo U).ρ (u x g) (y (u (g⁻¹ • x) g'))) := by
      rw [yCoc]
    simpa [u, mul_assoc, mul_smul, subgroupIncl, -ContinuousMonoidHom.coe_toMonoidHom] using!
      funext cocycle
  · ext g
    change V.ρ _ (y (u _ g)) = _
    simp [u, sOne]
  · have period : ∑ x, tensorAction Bcris (toGp (s x)) (ρ (s x)) (1 ⊗ₜ[ℤ_[p]] z (u x g)) =
        ∑ x, tensorAction Bcris (toGp (s x)) (ρ (s x))
          (tensorAction Bcris (toGp (u x g : Γ)) (ρ (u x g : Γ)) Y - Y) :=
      Finset.sum_congr rfl fun x _ ↦ congrArg _ (hY (u x g))
    rw [map_sum, ← (MulAction.bijective g⁻¹).sum_comp, TensorProduct.tmul_sum]
    simpa [u, ↓tensorAction_tensorAction, ↓map_sub, tensorAction, ← map_mul, ← mul_assoc]
      using period
  · cases hz
    ext
    simp [sum, e]

end

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient BdRPlus algebraMap

/-- Uniform reading of jumps, for j of open image. Some t in C_p, depending only on j, n, w,
works for all crystalline lattices T with jumps in [0,n], bases ε and x in T: there are z_s,
|z_s| ≤ 1, with t Σ z_s γ(tr u(ε_s)) the multiplicity of the jump w of r at γ, whenever r is
potentially crystalline, u(gy) = r(g)u(y), u(x) = 1. -/
lemma exists_uniform_trace_sum_eq_jump {p} [ThePrime p] Γ [Group Γ] [𝒥 : OverGp Γ p] n w : ∃ t,
  ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T) {ρ} x,
  IsCrystallineUpTo (R := ℤ_[p]) n ρ → ∃ z : ι → ℂ_[p], (∀ s, ‖z s‖ ≤ 1) ∧ ∀ γ (r :
  PadicRep Γ p) (u : T →ₗ[ℤ_[p]] _), (∀ g y, u (ρ g y) = (r.rep g).val * u y) → u x = 1 →
  IsPotCrys (matrixRep r.rep) → t * ∑ s, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  obtain ⟨e, K, H⟩ := Lift.uniform_period_bound Γ n
  replace K := algebraMap_apply _ Bcris BdR e ▸ (K.map _).ne_zero
  obtain ⟨⟨m, δ, he⟩, R, hR⟩ :=
    exists_associated_xi_pow (ne_zero_of_map (algebraMap_apply _ BdRPlus BdR e ▸ K)), ((localFieldOf
    Γ).essFiniteType_iff.1 inferInstance).choose_spec ▸ CoeffRing.exists_mem_of_mem_adjoin _
  let O := (toAlgHom ..).liftEquiv ℤ_[p] Amax R BdRPlus
  let ⟨c, B⟩ := (@End.isNilpotent_iff_of_finite Amax (_ ⧸ (((toAlgHom _ BPlus _).toLinearMap
    ∘ₗ Algebra.linearMap ..).coprod (.mulLeft _ (xi ^ m.succ • 1))).range.comap
    O.toLinearMap) _ _ _ _ p).2 (Quot.ind (O · |>.exists_Ainf_approx m.succ |>.imp fun l ⟨a, w, h⟩ ↦
    mod_cast (mk_eq_zero _).2 ⟨(a, w), by simp [← h, smul_def, ← algebraMap_apply]⟩))
  have B {z y} (h : O y = e • z) : ‖thetaBdR (p ^ (2 * m) * (δ * (p ^ c * z)))‖ ≤ 1 := by
    obtain ⟨a, w, k⟩ := by simpa [h, smul_def, ← he, pow_succ, mul_assoc, mul_left_comm (_ ^ c),
      ← mul_sub, ← eq_sub_iff_add_eq] using (mk_eq_zero _).1 congr($((p.cast_pow c).trans B) ⟦y⟧)
    cases xi_pow_dvd_iff.1 ⟨_, k⟩
    cases amaxImage.p_pow_mul_mem_of_dvd_mu ⟨_, xi_mul_tau.symm⟩ ⟨a, by simpa [smul_def]⟩
    convert (thetaAmax ‹_›).property; clear K B H hR
    simp_all [← thetaBPlus_algebraMap_Amax, ← thetaBdR_algebraMap_BPlus, ← algebraMap_apply,
      prime_xi.1]
  use (p ^ (2 * m) * thetaBdR δ * p ^ c)⁻¹; introv hx; choose _ U U' Q hr using H ε hx
  obtain ⟨⟨Y, Z⟩, W, k, ⟨W, rfl⟩, A, E, H, I⟩ :=
    exists_hodge_frame Γ le_top (isUnit_of_mul_isUnit_left
    (by rw [← map_mul, Q]; simp [smul_eq_diagonal_mul, K, Pi.isUnit_iff])) (.trans (by
    simp [comp_def]; rfl) <| congrArg (algebraMap ..).mapMatrix <| hr ·)
  let ⟨y, J⟩ : ∃ y, O.mapMatrix y = (algebraMap ..).mapMatrix Y := ⟨of (1 ⊗ₜ ⟨Y · ·,
    by clear * - hR A I; simp_all [← ext_iff]⟩), ext (by simp [O])⟩
  let D {κ R} (k : κ → ℤ) [Ring R] := diagonal (if w = k · then (1 : R) else 0)
  let z := W.val *ᵥ D k *ᵥ W⁻¹ *ᵥ (↑) ∘ ε.repr x
  refine ⟨_, fun s ↦ @B (z s) (mulVec (U.map (↑) * y * D k * y.adjugate * U'.map (↑))
    ((↑) ∘ ε.repr x) s) ?_, fun γ r u v o h ↦ ?_⟩
  · erw [O.map_mulVec, ← O.mapMatrix_apply]; simp [↓map_mul, O.map_adjugate, comp_def, ← map_det, *,
      z, (map_injective (IsFractionRing.injective _ BdR)
      (by
        simp only [mapMatrix_apply, Matrix.map_mul, map_map, Units.inv_eq_val_inv, coe_units_inv]
        erw [E, ← mul_assoc]
        simp [hodgeMatrix, D, mul_assoc]) : SemiconjBy (U.map (↑) *
      (algebraMap ..).mapMatrix Y) ((D k).map O) (W.val * D k * W.inv)), mul_assoc,
      mul_adjugate, -mapMatrix_apply, ← U.map_mul, map_smul', -TensorProduct.algebraMap_apply]
  obtain ⟨_, ⟨P, k₁, -, hJ, b, hb, eb⟩, -, β, hβ, eβ⟩ := Finite.of_basis ε,
    h.exists_isHodgeTateFrame (Pi.basisFun ..) γ, hasJumps_of_rows (γ := ofId ..) ε (W.map
    thetaBdR.toRingHom.mapMatrix.toMonoidHom)⁻¹ _ (by exact .of_forall (H.mono fun _ ↦
    inv_mul_apply_of_isHodgeTateFrame ∘ isHodgeTateFrame_of_hodgeMatrix))
  let F (y : T) : Matrix r.Index r.Index ℂ_[p] :=
    (↑P⁻¹ : Matrix r.Index r.Index ℂ_[p]) * (u y).map γ
  suffices ∑ s, thetaBdR _ • F _ = D k₁ * F x by
    simpa [F, Finset.mul_sum, mul_assoc, P.val.trace_mul_comm, D, o, hJ w, Multiset.count_map,
      ← isUnit_iff, NeZero.ne, AddMonoidHom.map_trace] using! congr((P * $this).trace)
  ext i c
  have entry (y : T) : F y i c = b i (u y *ᵥ Pi.single c 1) := by
    simp only [mulVec_single, MulOpposite.op_one, one_smul]
    conv_rhs => rw [pi_eq_sum_univ' (col (u y) c), map_sum]
    simp only [F]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smulₛₗ, mul_comm]
    congr 1
    simpa only [Pi.basisFun_apply] using (eb i j).symm
  simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, entry]
  refine (LinearMap.eqOn_span (f := dotProductBilin ℤ _ _ ∘ₗ .pi (.flip .id ∘ ε)) (g := .mulLeft
    .. ∘ₗ .flip .id x) (Set.forall_mem_image.2 fun l e ↦ ?_) (hodgeTateMaps.mem_span_same_weight hβ
    (hodgeTateMaps.pull (φ :=
    algebraMap ..) ⟨applyVec u _, by simp⟩ (by simp [v]) ⟨_, hb i⟩).property (β.mem_span _)) :)
  rw [← ε.sum_repr x, map_sum]
  simpa [-toRingHom_ofId, eβ, e.out, D, entrywise, smul_def, diagonal,
    apply_ite, ite_apply, mul_comm] using congr(thetaBdR ($((inv_smul_smul W _ : _ *ᵥ z = _)) l))

end

end GRH
