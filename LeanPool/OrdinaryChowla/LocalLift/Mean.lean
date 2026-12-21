/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Changes
public import LeanPool.OrdinaryChowla.LocalLift.Power
public import LeanPool.OrdinaryChowla.LocalLift.QuotientBranch
public import LeanPool.OrdinaryChowla.Vertical.Descent
public import LeanPool.OrdinaryChowla.Progressions.Estimates.OrbitBasepointNormalization

/-! # The central-average child

An invariant observable may be read on the rational quotient. A lift of
a global polynomial into the original manifold is adjusted by one
constant central translation. Thus the global comparison needs no
approximation in this branch.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.VectorPolynomial
open OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Vertical (family quotientExponent quotientExponent_two)
open Vertical.Central (action action_coe direction direction_eq)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e n k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {v : L}

theorem Data.constant_translate (a : Data D B π k p) (hz : ∀ w : L, ⁅v, w⁆ = 0)
    (hv : π v = 0) (t : Vertical.Angle) :
    let := D.metricSpace
    ∃ z, a.orbit.π z = 1 ∧ ∀ u i, a.orbit.read (z * u) i =
      (action D v hz).act t (a.orbit.read u i) := by
  let := D.metricSpace
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  let x : D.RealGroup := realBCHLine (direction D v) r
  let z := D.filtration.realification.constantPolynomialOrbit (fun _ : Unit => 1) x
  refine ⟨z, ?_, ?_⟩
  · apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    change VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ)
      (monomial (0 : Unit →₀ ℕ) x.coord) = 0
    have hx : realificationLieHom π x.coord = 0 := by
      change realificationLieHom π (r • direction D v) = 0
      rw [direction_eq, map_smul, map_smul, realificationLieHom_inclusion, hv, map_zero,
        smul_zero, smul_zero]
    rw [map_monomial]
    change monomial (0 : Unit →₀ ℕ) (realificationLieHom π x.coord) = _
    rw [hx, monomial, TensorProduct.tmul_zero]
  · intro u i
    rw [action_coe]
    simp only [orbit, OrbitNet.point, z, map_mul,
      NilpotentLieFiltration.polynomialOrbitEval_constant]
    rfl

variable {N P Q Q' H T : ℕ} {ε : ℝ}
  {g : Transport.Orbit B.filtration.realification}

theorem Data.mean_transfer (a : Data D B π (k + 1) p)
    (hz : ∀ w : L, ⁅v, w⁆ = 0) (hv : π v = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v}) (hI' : ∀ x ∈ I, π x = 0)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p)
    (hE : E.GeometryComplexityLE p)
    {q : ℝ} (a' : Data E B (lieQuotientDescend I π hI') k q)
    (hp : 0 ≤ p) (hQ : (Q : ℝ) ≤ Real.exp p)
    (hQ' : Real.exp ((p + 1 + quotientExponent s) ^ (quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    {C : Problem.{0} → Prop}
    (hc : C (a'.orbit.problem (Transport.progression B.filtration.realification) g N Q')) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g N Q).Branch P N ε T 0 1 C
      (a.orbit.averaged l g N Q (action D v hz) ε) := by
  let := D.metricSpace
  let := E.metricSpace
  let l := Transport.progression B.filtration.realification
  let f := projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf)
  have hproj (u) : a'.orbit.π (f u) = a.orbit.π u :=
    DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
      (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
      a.layers (fun _ => rfl)) _
  refine Problem.Branch.singleton _ hc ?_
  rintro r _ b F hF - ⟨h, hh, rfl⟩ hgap
  change ℕ → D.Space → ℂ at F
  have htest : LocalSieve.Allowed (X := D.Space) N Q dist F := hF
  obtain ⟨G, hG, hg⟩ := Vertical.descend_allowed D v hz I hI E hp a.source hE hΓ
    (fun i j => he j i) hQ hQ' hqq F htest
  have hag (n : ℕ) (hn : n < N) (u) (i : ℕ) :
      G n (a'.orbit.read (f u) i) = family (action D v hz) F n (a.orbit.read u i) := by
    simp only [orbit, OrbitNet.point, f, Direct.projectOrbit_eval]
    exact hg _ hn _
  refine ⟨G, hG, a'.orbit.read (f h), ⟨f h, (hproj h).trans hh, rfl⟩, ?_, ?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro z ha - ⟨u', hu', rfl⟩
    obtain ⟨u, rfl⟩ := quotient_surjective I hf u'
    have hu := (hproj u).symm.trans hu'
    obtain ⟨t, hle⟩ := Vertical.overall_translate (action D v hz) htest (a.orbit.read u)
    obtain ⟨w, hw, ha'⟩ := a.constant_translate hz hv t
    have hw' := ha (a.orbit.read (w * u))
      ⟨w * u, by rw [map_mul, hw, one_mul]; exact hu, rfl⟩
    rw [show a.orbit.read (w * u) = fun n => (action D v hz).act t (a.orbit.read u n)
        from funext (ha' u)] at hw'
    refine (le_of_eq ?_).trans (hle.trans hw')
    exact expect_congr rfl fun i hi => congrArg Complex.re (hag _ (mem_range.mp hi) u i)

/-- Height allowance for the mean on the quotient model. -/
def meanHeight (s : ℕ) (p : ℝ) :=
  changeHeight (quotientHeight p) + ((quotientHeight p + 1 + quotientExponent s)^
    (quotientExponent s) + 1)

theorem Data.mean_branch (a : Data D B π (k + 1) p)
    (hp : 0 ≤ p) (hz : ∀ w : L, ⁅v, w⁆ = 0) (hne : v ≠ 0) (hv : π v = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p)
    (hQ : 1 ≤ Q) (hq : (Q : ℝ) ≤ Real.exp p) (hg : g ∈ a.orbit.π.range)
    {q : ℝ} (hfinal : meanHeight s p ≤ q) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g (P * H) Q).Branch P (P * H) ε T 0 1 (Ranked s k P H q)
      (a.orbit.averaged l g (P * H) Q (action D v hz) ε) := by
  let := D.metricSpace
  let l := Transport.progression B.filtration.realification
  let I := centralIdeal v hz
  obtain ⟨n, _, E, hf, hΓ, hE, he⟩ := quotient_model D v I rfl hp a.source hsize
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I)) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ I)) := native_t2 E
  let := E.metricSpace
  have ha := quotientHeight_ge hp
  let a₀ := a.mono le_rfl ha
  have hI' := central_vanish hz hv
  have hp' := hp.trans ha
  let a' := a₀.quotient hp' I hI' (central_mem v hz) hne E hf hE he
  let r := (quotientHeight p + 1 + quotientExponent s) ^ (quotientExponent s)
  let Q' := ⌈Real.exp r⌉₊
  have hr : quotientHeight p ≤ r := by
    have h := quotientExponent_two s
    unfold r
    exact ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right
      (Nat.cast_nonneg _))).trans (le_self_pow₀ (by linarith) (by omega))
  have hqq : Q ≤ Q' := Nat.cast_le (α := ℝ) |>.mp
    (hq.trans ((Real.exp_le_exp.mpr (ha.trans hr)).trans (Nat.le_ceil _)))
  refine a₀.mean_transfer hz hv I rfl hI' E hf hΓ.le he hE a' hp'
    (hq.trans (Real.exp_le_exp.mpr ha)) (Nat.le_ceil _) hqq ?_
  have hr' := hp'.trans hr
  have hc := changeHeight_ge hp'
  have hc' : changeHeight (quotientHeight p) ≤ q :=
    (le_add_of_nonneg_right (add_nonneg hr' zero_le_one)).trans hfinal
  have hq' : r + 1 ≤ q := (le_add_of_nonneg_left (hp'.trans hc)).trans hfinal
  refine Ranked.native (a'.mono le_rfl hc') (hQ.trans hqq)
    ((ceil_exp_le_exp_add_one hr').trans (Real.exp_le_exp.mpr hq')) ?_
  obtain ⟨u, hu⟩ := hg
  refine ⟨projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf) u, ?_⟩
  exact (DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
    (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
    a.layers (fun _ => rfl)) _).trans hu

end Chowla.LocalLift
