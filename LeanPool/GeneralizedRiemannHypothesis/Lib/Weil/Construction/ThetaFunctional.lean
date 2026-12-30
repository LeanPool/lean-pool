/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Algebra.ProperConstSMul
public import Mathlib.Topology.Baire.CompleteMetrizable
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.FiniteMultiplier
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Unitary.SpaceBasic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.AdelicSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: The finite-adelic cocycle of the Weil operators written as a finite Gauss sum. Finite
cocycle is trivial: metaplectic cover splits over the finite-adelic unitary group. Adelic
multiplier, vacuum measure; the cocycle is trivial on the adelic unitary group. Existence and
uniqueness of the invariant theta functional; Poisson-type sum over rational points. -/

@[expose] public section

namespace GRH

noncomputable section

open Set Function MeasureTheory NumberField Submodule Matrix Complex ComplexOrder Gf
  Heisenberg.IsVacuum
variable {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]

/-- The action of G_f on finite adelic vectors by matrix multiplication, as a
`Heisenberg.MultiplierAction` for the finite vacuum, with multiplier Δ_f and cocycle
`stdLattice.finProjAction.1`. -/
def stdLattice.finProjAction : Σ c : Gf E ι → Gf E ι → ℂ,
    (finHeis E ι).MultiplierAction (latticeMeasure ..) finVac (Gf E ι) c where
  fst g h := finMultiplier g * finMultiplier h * finMultiplier (g * h)⁻¹ *
    ∫ x : ι → 𝔸f E, ∫ y : ι → 𝔸f E,
      finVac (h • x) * finVac ((g * h) • y) * (finHeis E ι).β x y *
        finVac (x + y) ∂latticeMeasure E ι ∂latticeMeasure E ι
  snd :=
    { beta_smul := by simp [finHeis, HSMul.hSMul, SMul.smul]
      measurePreserving := fun g ↦ ⟨by fun_prop, (map_mulVec_haar_finAdele ..).trans (by
        obtain := congr(‖$(finMultiplier_inv g)‖), finMultiplier_ne_zero g
        simp_all [finMultiplier, glMultiplier_inv, chiFin, chiAdelic, finIdeleAbs,
          Circle.norm_coe, abs_of_nonneg])⟩
      Δ := finMultiplier
      continuous_delta :=
        (isLocallyConstant_of_eventually_mul ((isOpen_Kf.eventually_mem (by simp)).mono
          fun _ h g ↦ by simpa using! glMultiplier_mul_of_mem g (one_mem _) h)).continuous
      Δ_one := finMultiplier_eq_one_of_mem (by simp)
      Δ_inv := finMultiplier_inv
      cocycle _ _ := rfl }

namespace stdLattice

open scoped Classical in
/-- The integrand of the double integral in the cocycle at `(g, s)`, made of the vacuum `finVac`
(ψ₀(c₀ x* x / 2) on Ô^ι, `0` off it) and the bicharacter `β` of `finHeisenberg`, is
`psi₀ E (conj(c₀) y* x)`, with `c₀ = traceOneAdele`, if `x + y`, `s x` and `g s y` lie in the
standard lattice, and `0` otherwise. -/
private lemma cocycleIntegrand_eq (g s : Gf E ι) (x y : ι → 𝔸f E) :
    finVac (s • x) * finVac ((g * s) • y) * (finHeis E ι).β x y * finVac (x + y) =
      if x + y ∈ stdLattice E ι ∧ s • x ∈ stdLattice E ι ∧ (g * s) • y ∈ stdLattice E ι then
        psi₀ E (star traceOneAdele * star y ⬝ᵥ x) else 0 := by
  -- The function `semichar` is invariant under unitary matrices and squares to `1` on the lattice.
  have h_smul (h : Gf E ι) (z : ι → 𝔸f E) : semichar (h • z) = semichar z := by
    simp [semichar, HSMul.hSMul, SMul.smul]
  split_ifs with h
  · obtain ⟨h_sum, hx, hy⟩ := h
    calc _ = semichar (s • x) * semichar ((g * s) • y) * (finHeis E ι).β x y *
          semichar (x + y) := by simp [finVac, semichar, h_sum, hx, hy]
      _ = psi₀ E (star traceOneAdele * star y ⬝ᵥ x) *
        (semichar (x + y) * semichar (x + y)) := by
        rw [h_smul, h_smul, semichar_add, mul_assoc]
      _ = psi₀ E (star traceOneAdele * star y ⬝ᵥ x) := by
        rw [semichar_mul_self h_sum, mul_one]
  · simp only [finVac]
    grind

/-- Let `(x₁, x₂)` and `(y₁, y₂)` be pairs whose sums and whose images under `(s, g s)` lie in the
standard lattice, and which differ by lattice vectors. Then `psi₀ E (conj(c₀) x₂* x₁)` and
`psi₀ E (conj(c₀) y₂* y₁)` agree. -/
private lemma phase_congr (g s : Gf E ι) {x₁ x₂ y₁ y₂ : ι → 𝔸f E}
    (hx : x₁ + x₂ ∈ stdLattice E ι) (hy : y₁ + y₂ ∈ stdLattice E ι)
    (hsx : s • x₁ ∈ stdLattice E ι) (hsy : s • y₁ ∈ stdLattice E ι)
    (hgsx : (g * s) • x₂ ∈ stdLattice E ι) (hgsy : (g * s) • y₂ ∈ stdLattice E ι)
    (hd₁ : -x₁ + y₁ ∈ stdLattice E ι) (hd₂ : -x₂ + y₂ ∈ stdLattice E ι) :
    psi₀ E (star traceOneAdele * star y₂ ⬝ᵥ y₁) = psi₀ E
      (star traceOneAdele * star x₂ ⬝ᵥ x₁) := by
  -- The pairing is unchanged when `s`, or `g * s`, is applied to both vectors.
  have h_fst' : star y₁ ⬝ᵥ (y₁ - x₁) ∈ Ô E := by
    rw [← star_mulVec_dot_mulVec s, mulVec_sub]
    exact dot_mem (sub_mem hsy hsx) hsy
  have h_snd' : star (y₂ - x₂) ⬝ᵥ x₂ ∈ Ô E := by
    rw [← star_mulVec_dot_mulVec (g * s), mulVec_sub]
    exact dot_mem hgsx (sub_mem hgsy hgsx)
  -- The two pairings differ by a combination of these four integral ones.
  have h_diff : star y₂ ⬝ᵥ y₁ = star x₂ ⬝ᵥ x₁ +
      ((star (y₁ + y₂) ⬝ᵥ (-x₁ + y₁) - star y₁ ⬝ᵥ (y₁ - x₁)) +
        (star (-x₂ + y₂) ⬝ᵥ (x₁ + x₂) - star (y₂ - x₂) ⬝ᵥ x₂)) := by
    simp [neg_add_eq_sub]
    ring
  refine psi₀_congr 0 (mul_mem (star_mem_Ô traceOneAdele_mem)
    (add_mem (sub_mem (dot_mem hd₁ hy) h_fst')
      (sub_mem (dot_mem hx hd₂) h_snd'))) ?_
  rw [h_diff, mul_add, star_zero, add_zero, add_zero]

/-- The pairs `(x, y)` of finite adelic vectors such that `x + y`, `s x` and `g s y` lie in the
lattice `Ô^ι`, as an `Ô E`-submodule. The integrand of the cocycle at `(g, s)` lives on it
(`cocycleIntegrand_eq`). -/
private def cocycleSubmodule {E : Type u_1} [Field E] [CMType E]
    (g s : Gf E ι) : Submodule (Ô E) ((ι → 𝔸f E) × (ι → 𝔸f E)) :=
  (intVectors (Ô E) ι).comap (.coprod 1 1) ⊓
    ((intVectors (Ô E) ι).comap (s.val.val • .id)).prod ((intVectors (Ô E) ι).comap ((g *
        s).val • .id))

/-- For the square of the Haar measure `latticeMeasure E ι`, which gives Ô^ι mass one, the pairs
`(x, y)` in `Ô^ι × Ô^ι` that lie in `cocycleSubmodule g s` (that is, `x + y`, `s x` and `g s y` are
again in `Ô^ι`) have volume `(‖Δ s‖ ^ 2)⁻¹ * (‖Δ (g * s)‖ ^ 2)⁻¹`, with `Δ = finMultiplier`. -/
private lemma measureReal_prod_inter_cocycleSubmodule (g s : Gf E ι) :
    ((latticeMeasure E ι).prod (latticeMeasure E ι)).real
        (((intVectors (Ô E) ι).prod (intVectors (Ô E) ι)).toAddSubgroup ∩
          (cocycleSubmodule g s).toAddSubgroup) =
      (‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ := by
  -- On pairs of lattice vectors the condition on the sum is automatic, so the set is a product.
  have h_set : (SetLike.coe ((intVectors (Ô E) ι).prod (intVectors (Ô E) ι)).toAddSubgroup ∩
      (cocycleSubmodule g s).toAddSubgroup) =
      {x : ι → 𝔸f E | s.val.val *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} ×ˢ
        {y : ι → 𝔸f E | (g * s).val.val *ᵥ y ∈ stdLattice E ι ∧ y ∈ stdLattice E ι} :=
    Set.ext fun ⟨x, y⟩ ↦ ⟨fun ⟨⟨hx, hy⟩, _, hsx, hgsy⟩ ↦ ⟨⟨hsx, hx⟩, hgsy, hy⟩,
      fun ⟨⟨hsx, hx⟩, hgsy, hy⟩ ↦ ⟨⟨hx, hy⟩, add_mem hx hy, hsx, hgsy⟩⟩
  rw [h_set, measureReal_prod_prod, latticeMeasure_inter_eq_glMultiplier,
    latticeMeasure_inter_eq_glMultiplier, finMultiplier, finMultiplier]

/-- In the product of multipliers on the left of the Gauss sum identity
`exists_gauss_sum_finProjAction`, the volume factors
`(‖Δ s‖ ^ 2)⁻¹ * (‖Δ (g * s)‖ ^ 2)⁻¹` cancel against `Δ x * Δ x⁻¹ = ‖Δ x‖ ^ 2` for `x = s` and
`x = g * s`, with `Δ = finMultiplier`: only `Δ g` and the factor `z` remain. -/
private lemma finMultiplier_mul_smul_mul_eq (g s : Gf E ι) (z : ℂ) :
    finMultiplier g * finMultiplier s * finMultiplier (g * s)⁻¹ *
        (((‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ : ℝ) • z) *
          finMultiplier s⁻¹ * finMultiplier (g * s) = z * finMultiplier g := by
  have h_sq (x : Gf E ι) :
      ((‖finMultiplier x‖ : ℝ) : ℂ) ^ 2 = finMultiplier x⁻¹ * finMultiplier x := by
    rw [finMultiplier_inv, Complex.conj_mul']
  push_cast [Complex.real_smul, h_sq]
  field_simp [finMultiplier_ne_zero]

/-- The cocycle as a finite Gauss sum. For `g`, `s` in the finite unitary group there are a finite
module `Q` over the ring `Ô E` of integral finite adeles, in the larger of the universes `u_1` of
`E` and `u_2` of `ι`, and a function `γ` from `Q` to the finite adeles with the following
properties. Take the cocycle `c = finProjAction.1` of the matrix action of `Gf E ι` on the finite
Heisenberg datum, the multiplier `Δ = finMultiplier` (`glMultiplier` of the underlying invertible
matrix) and the character `ψ₀ = psi₀ E`, z ↦ ψ_f(j α conj(α) z). Then (a)
`c g s * Δ s⁻¹ * Δ (g * s)` is the sum of `ψ₀ (γ q)` over `Q` times `Δ g`; and for all `t` in `Ô E`
and `q` in `Q`, (b) `γ (t • q)` and `star t * t * γ q` have the same value under `ψ₀`, and (c)
`t • q = 0` if the matrix `t • s⁻¹` has entries in `Ô E`. -/
lemma exists_gauss_sum_finProjAction (g s : Gf E ι) :
    ∃ (Q : ModuleCat.{max u_1 u_2} (Ô E)) (_ : Fintype Q) (γ : Q → 𝔸f E),
      -- (a) the cocycle is a sum over the finite module `Q`, up to values of `finMultiplier`
      finProjAction.1 g s * finMultiplier s⁻¹ * finMultiplier (g * s) =
        (∑ q : Q, psi₀ E (γ q)) * finMultiplier g ∧
      ∀ (t : Ô E) (q : Q),
        -- (b) `γ` is hermitian-quadratic modulo the kernel of `psi₀ E`
        psi₀ E (γ (t • q)) = psi₀ E (star (t : 𝔸f E) * t * γ q) ∧
        -- (c) `t` kills `Q` when `t • s⁻¹` is integral
        ((t : 𝔸f E) • ((s⁻¹ : Gf E ι) : Matrix ι ι (𝔸f E)) ∈ (Ô E).matrix → t • q = 0) := by
  -- The integrand is `ψ₀ ∘ F` on the compact module `M`, where it is constant on the cosets of
  -- `M ∩ (L × L)`, so the cocycle is a sum over the finite quotient `Q = M / (M ∩ (L × L))`.
  classical
  let L : Submodule (Ô E) (ι → 𝔸f E) := intVectors (Ô E) ι
  let M : Submodule (Ô E) ((ι → 𝔸f E) × (ι → 𝔸f E)) := cocycleSubmodule g s
  let F (p : (ι → 𝔸f E) × (ι → 𝔸f E)) : 𝔸f E := star traceOneAdele * star p.2 ⬝ᵥ p.1
  have hM : IsCompact (SetLike.coe M.toAddSubgroup) :=
    ((isCompact_stdLattice.preimage_smul s.val).prod (isCompact_stdLattice.preimage_smul (g *
        s).val))
      |>.inter_left (isCompact_stdLattice.isClosed.preimage continuous_add)
  have hL : IsOpen (SetLike.coe (L.prod L).toAddSubgroup) :=
    isOpen_stdLattice.prod isOpen_stdLattice
  have h_fin : Fintype (M.toAddSubgroup ⧸ (L.prod L).toAddSubgroup.addSubgroupOf M.toAddSubgroup) :=
    AddSubgroup.fintypeOfIndexNeZero (hM.relIndex_ne_zero_add hL)
  have h_integrand (x y : ι → 𝔸f E) : (SetLike.coe M.toAddSubgroup).indicator
    (psi₀ E ∘ F) (x, y) =
      finVac (s • x) * finVac ((g * s) • y) * (finHeis E ι).β x y * finVac (x + y) := by
    rw [cocycleIntegrand_eq, indicator_apply]
    congr 1
  -- Invariance: for `x`, `y` in `M` with `y - x` in `L × L`, the difference `F y - F x` is
  -- integral.
  have h_inv (x y : M.toAddSubgroup) (h : -x.val + y ∈ (L.prod L).toAddSubgroup) :
      (psi₀ E ∘ F) y = (psi₀ E ∘ F) x := by
    obtain ⟨⟨x₁, x₂⟩, hx_sum, hx₁, hx₂⟩ := x
    obtain ⟨⟨y₁, y₂⟩, hy_sum, hy₁, hy₂⟩ := y
    obtain ⟨hd₁, hd₂⟩ := h
    exact phase_congr g s hx_sum hy_sum hx₁ hy₁ hx₂ hy₂ hd₁ hd₂
  refine ⟨.of _ (M ⧸ submoduleOf (L.prod L) M), h_fin, fun q ↦ F q.out, ?_, fun t q ↦ ⟨?_, ?_⟩⟩
  · let ν : Measure ((ι → 𝔸f E) × (ι → 𝔸f E)) := (latticeMeasure E ι).prod (latticeMeasure E ι)
    have h_int : IntegrableOn (psi₀ E ∘ F) M.toAddSubgroup ν :=
      hM.integrableOn _ (continuous_psi₀.comp (by fun_prop))
    -- The double integral is the integral of `psi₀ E ∘ F` over `M`, so a volume times a
    -- sum.
    simp_rw [finProjAction, ← h_integrand]
    have h_double :
        ∫ x : ι → 𝔸f E, ∫ y : ι → 𝔸f E, (SetLike.coe M.toAddSubgroup).indicator
          (psi₀ E ∘ F) (x, y)
            ∂latticeMeasure E ι ∂latticeMeasure E ι =
          ν.real ((L.prod L).toAddSubgroup ∩ M.toAddSubgroup) •
            ∑ q : M.toAddSubgroup ⧸ (L.prod L).toAddSubgroup.addSubgroupOf M.toAddSubgroup,
              psi₀ E (F q.out.val) := by
      rw [← integral_prod _ (h_int.integrable_indicator hM.measurableSet),
        integral_indicator hM.measurableSet, setIntegral_eq_finsum hM hL h_inv,
        finsum_eq_sum_of_fintype]
      rfl
    rw [h_double, measureReal_prod_inter_cocycleSubmodule g s]
    -- The sum over `Q` is by definition the sum over the quotient of additive groups.
    exact finMultiplier_mul_smul_mul_eq g s _
  · -- `t • q.out` represents `t • q`, and `F` is sesquilinear.
    refine (h_inv (t • q.out) (t • q).out
      ((Submodule.Quotient.eq' (submoduleOf (L.prod L) M)).1 (by simp))).trans ?_
    have h_sesq (p : (ι → 𝔸f E) × (ι → 𝔸f E)) : F (t • p) = star t.val * t * F p := by
      simp [F, Subring.smul_def]
      ring
    exact congrArg (psi₀ E) (h_sesq q.out.val)
  · -- For `(x₁, x₂)` in `M`, `t • x₁ = (t • s⁻¹) (s x₁)` and `t • (x₁ + x₂)` lie in `L`.
    refine q.inductionOn fun x ht ↦ ?_
    have h_sx : s.val.val *ᵥ x.val.1 ∈ stdLattice E ι := x.property.2.1
    have h_fst : (t • x).val.1 ∈ L := by simpa [smul_mulVec] using! IsIntMatrix.mulVec ht h_sx
    have h_sum : (t • x).val.1 + (t • x).val.2 ∈ L := (t • x).property.1
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨h_fst, (add_mem_cancel_left h_fst).1 h_sum⟩


end stdLattice

variable {E ι : Type _} [Field E] [CMType E] [Fintype ι]
  [WeilData E] ⦃s : Gf E ι⦄

lemma stdLattice.finProjAction_cocycle_eq_one_of_mem (hs : s ∈ Kf E ι) g :
  finProjAction.1 g s = 1 := by
  choose M _ γ e h k using exists_gauss_sum_finProjAction g s
  apply mul_right_cancel₀ (finMultiplier_ne_zero g)
  simpa [↓finMultiplier_eq_one_of_mem, *, finMultiplier, ← glMultiplier_mul_of_mem g (one_mem _) hs,
    Fintype.sum_eq_single _ (absurd <| by
    simpa using k 1 · (by simpa using! hs.isIntMatrix_inv)), by simpa using h 0] using e

private lemma stdLattice.norm_finProjAction (g s : Gf E ι) : ‖finProjAction.1 g s‖ = 1 := by
  have triple := congr((fun v ↦ √‖modelInner v v‖) ($(weilOp_triple
    finProjAction.2 g s) isVacuum_finVac.vacElem)).symm
  simpa [finProjAction_cocycle_eq_one_of_mem, -weilOp, isVacuum_finVac.apply_zero] using triple

private lemma finMultiplier_div_nonneg_of_isSplit {w : FinPlace E} (hw : w.IsSplit)
    {a s : Gf E ι} (ha : a ∈ supportedOn ι {w}) (hs : s ∈ supportedOn ι {w}) :
    0 ≤ finMultiplier a / finMultiplier (a * s) / finMultiplier s⁻¹ := by
  let cut (x : Gf E ι) : GL ι (𝔸f E) := cutGL (idem_mul_self {w}) x.val
  have value {x : Gf E ι} (hx : x ∈ supportedOn ι {w}) :
      finMultiplier x = ‖glMultiplier (cut x)‖ ^ 2 * starRingEnd ℂ (chiFin (cut x).det) :=
    finMultiplier_eq_of_supportedOn (by simp [Set.disjoint_singleton_left, hw]) hx
  have phase : chiFin (cut (a * s)).det * chiFin (cut s⁻¹).det = chiFin (cut a).det := by
    rw [← map_mul, ← map_mul, show cut (a * s) * cut s⁻¹ = cut a by simp [cut]]
  have nonzero (x : Gf E ι) : starRingEnd ℂ (chiFin (cut x).det) ≠ 0 :=
    star_ne_zero.2 (chiFin.toHomUnits _).ne_zero
  rw [value ha, value (mul_mem ha hs), value (inv_mem hs), ← phase, map_mul]
  field_simp [nonzero]
  positivity

/-- Triviality of the finite cocycle: every s in G_f lies in the subgroup
`Heisenberg.IsVacuum.cocycleRadical` for the action `stdLattice.finProjAction` on the finite vacuum,
that is, c(g,s) = 1 for all g in G_f. -/
lemma stdLattice.mem_cocycleRadical :
  s ∈ cocycleRadical finProjAction.2 (finProjAction_cocycle_eq_one_of_mem (by simp)) :=
  s.mem_of_Kf_le_of_supportedOn_le finProjAction_cocycle_eq_one_of_mem fun w s hs ↦ by
  wlog! h : w.IsSplit → (s⁻¹.atPlace w).val ∈ (LocInt w).matrix generalizing s
  · exact (mul_mem_cancel_left (this _ (atSplit_mem_supportedOn h.1 _⁻¹)
      (by
        simp_all only [mem_supportedOn, mem_singleton_iff, ne_eq, not_false_eq_true, map_inv,
          coe_units_inv, forall_const, inv_inv, atPlace_atSplit]
        exact ((saturatingElem s⁻¹.val).property.map_evalAt w).1))).1 (this _
      (mul_mem (by simp) hs) (by
      simpa [h] using! ((saturatingElem s⁻¹.val).property.map_evalAt _).2.1))
  intro g
  obtain ⟨M, _, γ, sumIdentity, c⟩ := exists_gauss_sum_finProjAction g s
  obtain ⟨a, ha, R, hb, rfl, -⟩ := g.exists_supportedOn_mul_trivialOn {w}
  have N := norm_finProjAction (a * R) s
  have hMul (x : Gf E ι) (hx : x ∈ supportedOn ι {w}) :
      finMultiplier (x * R) = finMultiplier x * finMultiplier R :=
    glMultiplier_mul (atPlace_eq_one_or hx hb)
  have e : finProjAction.1 (a * R) s * finMultiplier s⁻¹ * finMultiplier (a * s) =
      (∑ q : M, psi₀ E (γ q)) * finMultiplier a := by
    simpa [← (commute_supportedOn_trivialOn hs hb).right_comm, hMul, ha, hs, mul_mem,
      field, finMultiplier_ne_zero] using sumIdentity
  let t : Ô E := ⟨idem ({star w}ᶜ : Set (FinPlace E)), idem_mem_Ô _⟩
  have k (q : M) : t • q = 0 := by
    apply (c t q).2
    intro i j
    apply idem_mul_mem_Ô.2
    intro u hu
    obtain rfl | huw := eq_or_ne u w
    · exact h (fun equality ↦ hu (Set.mem_singleton_iff.2 equality.symm)) i j
    · have away : star u ≠ w := fun equality ↦
        hu (Set.mem_singleton_iff.2 (by simpa using congrArg star equality))
      have supported := mem_supportedOn.1 (inv_mem hs) u huw away
      change Valued.v ((s⁻¹.atPlace u).val i j) ≤ 1
      rw [supported]
      by_cases hij : i = j <;> simp [hij]
  by_cases! hw : w.IsSplit
  · apply N ▸ eq_coe_norm_of_nonneg
    have phaseOne (q : M) : psi₀ E (γ q) = 1 := by
      have complementNorm : (1 - star t.val) * (1 - t) = 0 := by
        ext1
        simp [t, idem_apply]
        grind
      simpa [sub_smul, k, complementNorm] using (c (1 - t) q).1
    have quotient : finProjAction.1 (a * R) s =
        Fintype.card M * (finMultiplier a / finMultiplier (a * s) / finMultiplier s⁻¹) := by
      simpa [phaseOne, field, finMultiplier_ne_zero, mul_right_comm] using e
    rw [quotient]
    exact mul_nonneg (Nat.cast_nonneg _) (finMultiplier_div_nonneg_of_isSplit hw ha hs)
  · obtain ⟨⟨r, e', _⟩, i, _, _⟩ := StablyUnram.exists_sq_eq_q_of_inert hw, ‹WeilData E›.exists_i_c₀
    have d t (m : t ∈ supportedOn ι {w}) := by simpa [WeilData.υ_inert, hw, ← e',
      ← finMultiplier.eq_1] using (glMultiplier_eq_pow_of_local
      (mem_supportedOn.1 m · · (by grind [star_star])) ((saturatingElem _).property.map_evalAt _))
    apply eq_one_of_orbits (algebraMap _ (Ô E) i • ·) (psi₀ E ∘ γ) (-r) (by grind [Int.ModEq])
      (by simpa using c 0) (fun q ↦ ⟨isOfFinOrder_ψf _, ?_⟩) N (by
      simpa [*, IsSelfAdjoint, AddChar.map_neg_eq_inv, inv_eq_conj] using
        Weil.normNegOne (E := E).isUnit
        |>.smul_bijective.sum_comp (psi₀ E ∘ γ)) (by
      simpa [*, mul_mem, mul_assoc, ← pow_add] using e)
    simpa [*, ← map_mul, ← coe_star_ringOfIntegers, smul_smul, sub_smul] using
      (isUnit_Ô.2 fun u ↦ by
        by_cases u = w <;> norm_num [t, star_injective.eq_iff' hw, *]
        simpa [map_ofNat] using
          v_algebraMap_eq_one (u.isPrime.notMem_of_isCoprime_of_mem (Odd.coprime_two_right (by
        grind)).cast u.asIdeal.absNorm_mem) : IsUnit (t - 1 - 1)).smul_eq_zero (x := q)

/-- The matrix action of the finite adelic unitary group on the finite Heisenberg datum with
multiplier Δ_f, packaged with the fact that its cocycle is identically 1. -/
def finAction : (stdLattice.finHeis E ι).MultiplierAction (latticeMeasure ..) stdLattice.finVac
  (Gf E ι) := {stdLattice.finProjAction.2 with cocycle g _ := stdLattice.mem_cocycleRadical g}

open Matrix Measure U Heisenberg G WeilData ComplexConjugate IsVacuum
variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*}
  [Fintype n] {s : n → _} (g : G E s)

/-- The multiplier Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ) for g in G, d_τ the block of g_τ on the
negative coordinates. -/
def weilMultiplier := (∏ w, realMultiplier (g.1 w)) * finMultiplier g.2


/-- The Haar measure on 𝔸^n that is the image of the product of `realMeasure` and `latticeMeasure`
under the isomorphism `adelicSum` from real and finite coordinates. -/
def vacuumMeasure : Measure (n → 𝔸 E) :=
  ((realMeasure _).prod (latticeMeasure E n)).map (adelicSum E 1).equiv

instance isAddHaarMeasureVacuum : IsAddHaarMeasure (vacuumMeasure (E := E) (n := n)) :=
  (adelicSum E (1 : n → ℤˣ)).equiv.isAddHaarMeasure_map _

instance isVacuum_vacuumFn : (adelicHeis E s).IsVacuum vacuumMeasure vacuumFn :=
  (adelicSum ..).isVacuum

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n] {s : n → _}
  (g : G E s)

instance : DistribMulAction (G E s) (n → 𝔸 E) := .compHom _ toUnitary.toMonoidHom

@[simp] lemma smul_eq_mat_mulVec x : g • x = g.mat *ᵥ x := rfl

instance : ContinuousSMul (G E s) (n → 𝔸 E) := ⟨by simp only [smul_eq_mat_mulVec]; fun_prop⟩

end

/-- The continuous, β- and measure-preserving action of the adelic unitary group on 𝔸^n by matrices,
with multiplier Δ and trivial cocycle: Δ(g)Δ(h)·conj Δ(gh) times the vacuum integral is 1.

Known result: Adelic Weil representation of a unitary group and the invariant theta functional. -/
@[simps Δ] def adelicAction : (adelicHeis E s).MultiplierAction vacuumMeasure vacuumFn (G E s) where
  Δ := weilMultiplier
  beta_smul := by simp [adelicHeis, mat, ↓form_mulVec_mulVec]
  continuous_delta := .mul (by fun_prop [realMultiplier]) finAction.continuous_delta.snd'
  Δ_one := by simp [weilMultiplier, realMultiplier, finMultiplier_eq_one_of_mem]
  Δ_inv g := by simp [weilMultiplier, realMultiplier, finMultiplier_inv, ← principalMinor_coe_inv]
  measurePreserving g := by
    have measurableAction : Measurable (fun x : n → 𝔸 E ↦ g • x) := by
      change Measurable (fun x : n → 𝔸 E ↦ g.mat *ᵥ x)
      fun_prop
    exact .of_semiconj ⟨by fun_prop, rfl⟩
      (.prod ((realAction _).measurePreserving (blockU g.1)) (finAction.measurePreserving g.2))
      (fun y ↦ (mat_mulVec_adelicSum g y).symm) measurableAction
  cocycle g h := by
    have multiplied := congrArg₂ (· * ·)
      ((realAction _).cocycle (blockU g.1) (blockU h.1)) (finAction.cocycle g.2 h.2)
    simpa only [weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv, smul_eq_mat_mulVec,
      ← map_add, OrthogonalSum.beta_equiv, realAction, (adelicSum E s).integral_eq_integral_prod,
      mat_mulVec_adelicSum, OrthogonalSum.vac_equiv, ← integral_prod_mul, mul_mul_mul_comm _ _
      (_ * _), mul_mul_mul_comm _ (realVac _), mul_mul_mul_comm _ (realMultiplier _)] using!
      multiplied.trans (one_mul 1)

namespace Space

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type _} [Fintype n] {s : n → ℤˣ}
  (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeis E s) →L[ℂ] ℂ)

/-- The rational points of V: the additive subgroup of 𝔸^n of vectors x⁻¹y, y in E^n, with x the
adelic frame of V. -/
def ratVectors := V.vecAtPoint.toAddMonoidHom.range

omit [WeilData E] in
lemma mem_ratVectors_iff {y} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ _root_.GRH.ratVectors E n :=
  exists_congr fun _ ↦ inv_smul_eq_iff (g := V.x)

instance : CompactSpace (_ ⧸ V.ratVectors) := (Homeomorph.Quotient.congr (.smul V.x⁻¹) (by simp
  [QuotientAddGroup.leftRel_eq, mem_ratVectors_iff, mulVec_neg, Units.smul_def])).compactSpace (X :=
  _ ⧸ _root_.GRH.ratVectors ..)

attribute [local simp↓] add_left add_right modelInner_heisOp_vacElem

lemma beta_vecAtPoint_eq_one x y : (adelicHeis E s).β (V.vecAtPoint x)
  (V.vecAtPoint y) = 1 := by simp [adelicHeis, stdForm_vecAtPoint, ← map_mul]

/-- A bounded functional ℓ on 𝒮(V) is invariant under the rational Heisenberg operators:
ℓ(ϱ(γ)v) = ℓ(v) for all v and all γ in `Space.ratVectors`. -/
def IsRatInvariant := ∀ γ ∈ V.ratVectors, ∀ v, ℓ (heisOp γ v) = ℓ v

/-- A theta functional of V: a bounded θ on 𝒮(V), invariant under the rational Heisenberg
operators, with |θ(ϱ(x)vac)|² of mean 1 over 𝔸^n modulo rational points. -/
def IsThetaFunctional := V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x ↦ θ (heisOp x vacElem) * conj (θ (heisOp x vacElem))) = 1

variable {V ℓ ℓ' θ} (h : V.IsThetaFunctional θ) (h' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ)
  {c : ℂ}
  (hc : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x vacElem) * conj (ℓ' (heisOp x vacElem))) = c)
  (f' f : Model (adelicHeis E s))

lemma isDualFamily_beta_sq : IsDualFamily V.ratVectors fun γ x ↦
  (adelicHeis E s).β x (V.vecAtPoint γ) ^ 2 := by
  use fun _ ↦ ⟨(adelicHeis E s).cont.curry_left.pow 2, ?_⟩, ?_, ?_, ?_, fun x h ↦
    V.mem_ratVectors_iff.2 (mem_ratVectors.2 fun i ↦ mem_ratAdeles_of_psi fun a ↦
    cast ?_ (h (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a))))), fun x h ↦ V.vecAtPoint_injective
    (star_injective (.trans (dotProduct_eq_zero _ fun w ↦ eq_zero_of_forall_stdAddChar_eq_one
    fun u ↦ cast ?_ (h (stdForm E s *ᵥ toAdele (j⁻¹ : E) • u • w))) (by simp)))
  iterate 4 simp [ratVectors, beta_vecAtPoint_eq_one, mul_pow]
  repeat simp [-Pi.single_apply, adelicHeis, sq, vecAtPoint, comp_def, Circle.ext_iff, ← map_add,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← add_mul, ← map_mul, ← mul_assoc (toAdele j),
    j_ne_zero, mul_assoc, map_J_inv, star_mulVec_dotProduct, RingHom.map_mulVec,
    -mulVec_single, -single_vecMul, Pi.apply_single fun _ ↦ @toAdele E ..]

lemma summable_modelInner : Summable fun γ ↦ modelInner f' (heisOp (V.vecAtPoint γ) f) :=
  (wiener_bound (modelInner f') (u := vacElem) (by simp [vacuumFn]) (.id _) f'.property.1 id
  (by simp [← conj_modelInner])).elim fun _ ⟨k, _, h⟩ ↦ Summable.of_eNorm
  ((h V.vecAtPoint.toAddMonoidHom f).trans_lt ((isCovolOneLattice_ratVectors.finite_preimage
  (k.preimage_smul V.x⁻¹)).cast_ncard_eq ▸ by tauto)).ne

namespace IsRatInvariant

include h' hℓ

lemma isContPeriodic : IsContPeriodic V.ratVectors fun x ↦
  ℓ (heisOp x f) * conj (ℓ' (heisOp x f')) := ⟨by fun_prop,
  fun _ g x ↦ by simp [← h' _ g (heisOp x _), ← hℓ _ g (heisOp x _), mul_mul_mul_comm]⟩

include hc

lemma quotMean_eq : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x f) * conj (ℓ' (heisOp x f'))) =
  c * modelInner f' f := hc ▸ integral_form_eq_mul_modelInner (fun _ ↦
  (innerSL ℂ).bilinearComp (ℓ' ∘L _) (ℓ ∘L _)) (h'.isContPeriodic hℓ · · |>.integrable_out)
  (by simpa [mul_mul_mul_comm] using! fun _ _ _ ↦ quotMean_translate (h'.isContPeriodic hℓ ..) _) ..

lemma hasSum_modelInner : HasSum (fun γ ↦ c * modelInner f' (heisOp (V.vecAtPoint γ) f)) (ℓ f * conj
  (ℓ' f')) := by simpa using isDualFamily_beta_sq.fourier_inversion (h'.isContPeriodic hℓ ..)
                   ((summable_modelInner ..).mul_left c) (fun γ ↦ by
  simp only [← h'.quotMean_eq hℓ hc]; congr with x
  simp [← hℓ _ ⟨γ, rfl⟩ (heisOp x _), add_comm, field, mul_assoc]) 0

end IsRatInvariant

/-- Every space V has a theta functional: a bounded functional θ on 𝒮(V), invariant under the
rational Heisenberg operators, with |θ(ϱ(x)vac)|² of mean 1 over 𝔸^n modulo the rational
points.

Known result: Adelic Weil representation of a unitary group and the invariant theta functional. -/
lemma exists_isThetaFunctional : ∃ θ, V.IsThetaFunctional θ := by
  by_contra! n
  have k ℓ (hℓ : V.IsRatInvariant ℓ) u : ℓ u = 0 := (CStarAlgebra.nonneg_iff_eq_mul_star_self.1
    (integral_nonneg fun _ ↦ mul_star_self_nonneg _)).elim fun s e ↦
    have := And.intro (hℓ.hasSum_modelInner hℓ e u u).tsum_eq (n (s⁻¹ • ℓ))
    by by_cases s = 0 <;> simp_all [IsThetaFunctional, IsRatInvariant, mul_mul_mul_comm]
  let ℓ u := continuousLinearMapOfTendsto (∑ γ ∈ ·, modelInner u ∘L heisOp (V.vecAtPoint γ))
    (by simpa [tendsto_pi_nhds] using! (summable_modelInner u · |>.hasSum))
  simpa [vacuumFn] using (isDualFamily_beta_sq.tsum_coeff_eq_quotMean id (S := {0}) (by simp)
    (summable_modelInner vacElem vacElem)).trans congr(quotMean _ fun a ↦ $((tsum_congr
    (by simp [field])).trans (k (ℓ (heisOp (-a) vacElem)) (fun _ ⟨γ, h⟩ f ↦ .trans (tsum_congr (by
    simp [beta_vecAtPoint_eq_one, ← h])) ((Equiv.addRight γ).tsum_eq _)) (heisOp (-a) vacElem))))

namespace IsThetaFunctional

include h

lemma exists_eq_apply_smul : ∃ u, ∀ ℓ, V.IsRatInvariant ℓ → ℓ = ℓ u • θ :=
  (θ.toLinearMap.surjective_of_ne_zero (fun _ ↦ by
      simp_all [DFunLike.ext_iff, IsThetaFunctional]) 1).imp
  fun u _ ℓ hℓ ↦ have k f := ((h.1.hasSum_modelInner hℓ rfl u f).unique
    (by simpa using (h.1.hasSum_modelInner h.1 h.2 ..).mul_left _)); by ext; simp at *; grind

/-- If θ is a theta functional of V, every bounded functional ℓ on 𝒮(V) invariant under the
Heisenberg operators ϱ(γ), γ a rational point of V, is a complex multiple of θ. -/
lemma eq_smul (hℓ : V.IsRatInvariant ℓ) : ∃ c : ℂ, ℓ = c • θ :=
  ⟨_, h.exists_eq_apply_smul.choose_spec _ hℓ⟩

lemma injective_apply_heisOp : Injective fun f x ↦ θ (heisOp x f) := fun _ _ e ↦
  sub_eq_zero.1 (eq_zero_of_modelInner_self
  (by simp [← (h.1.quotMean_eq h.1 h.2 ..).trans (one_mul _), congrFun e]))

end IsThetaFunctional

end Space

end

end GRH
