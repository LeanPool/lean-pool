/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.ExtendFrom
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GaloisCohomology.CyclicClass
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Crystalline.NonUnitalUnits
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdeleIdempotent

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `sum_inv_minFac_sq_le_finrank` adapts `Ideal.card_primesOverFinset_le_finrank` from
-- `Mathlib/NumberTheory/RamificationInertia/Basic.lean`.

/-! Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Finite ideles: principal, local, S-ideles, openness, compactness, almost-everywhere
unramified characters. Euler products over primes of a number field, Dirichlet density, Dirichlet
series identity. -/

@[expose] public section

namespace GRH

noncomputable section

open IsDedekindDomain Set Units FiniteAdeleRing
variable {K} [Field K] [NumberField K]

/-- The diagonal homomorphism from K^× to the finite ideles of K. -/
abbrev principalIdele := map (algebraMap K (𝔸f K)).toMonoidHom

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-- The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
elsewhere. -/
def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)

/-- The homomorphism from the finite ideles of K to the units of `𝔸` K sending a to (1, a),
with component 1 at every infinite place. -/
abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ := map (.inr ..)

/-- For a finite place v of K, the homomorphism from K_v^× to the ideles of K placing x at v and
1 at all other places, finite and infinite. -/
def locFullIdele := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))

/-- The homomorphism sending a finite idele to its component in K_v^×. -/
def ideleAt := map (evalAt v).toMonoidHom

/-- The group of finite ideles of K whose components at all places outside S are units. -/
def idelesUnitOff := ⨅ v ∉ S, ((map Valued.v.toMonoidHom).comp (ideleAt v)).ker

@[simp] lemma locIdele_same x : (locIdele v x).val v = x := by simp [locIdele]

@[simp] lemma ideleAt_locIdele x : ideleAt v (locIdele v x) = x := ext (locIdele_same ..)

@[fun_prop] lemma continuous_ideleAt : Continuous (ideleAt v) := (continuous_evalAt v).units_map

lemma finite_idele_val_ne_one : {v | Valued.v (a.val v) ≠ 1}.Finite :=
  unitsEquiv_finite_valued_eq_one _

lemma coe_idelesUnitOff_empty : idelesUnitOff ∅ = (Ô K).units := by ext; simp [idelesUnitOff, mem_Ô,
                    forall_and, (Ô K).mem_units_iff, ← mabs_le_one, mabs_le', ← map_inv]; rfl

lemma isOpen_idelesUnitOff : (idelesUnitOff S).IsOpen := Subgroup.isOpen_mono
  (coe_idelesUnitOff_empty.ge.trans (biInf_mono nofun)) ((Ô K).isOpen_units isOpen_Ô)

variable {S a v w}

@[simp] lemma locIdele_of_ne (h : w ≠ v) x : (locIdele v x).val w = 1 := by simp_all [locIdele]

@[simp] lemma ideleAt_locIdele_of_ne (h : w ≠ v) x : ideleAt w (locIdele v x) = 1 :=
  ext (locIdele_of_ne h x)

@[simp] lemma mem_idelesUnitOff : a ∈ idelesUnitOff S ↔ ∀ v ∉ S, Valued.v (a.val v) = 1 := by
  simp [idelesUnitOff, ← val_inj, ideleAt]

lemma idelesUnitOff_mono {T} : S ⊆ T → idelesUnitOff S ≤ idelesUnitOff T := biInf_mono ∘ by tauto

lemma isCompact_idelesUnitOff_empty : IsCompact (SetLike.coe (@idelesUnitOff K _ _ ∅)) :=
  coe_idelesUnitOff_empty.substr ((Ô K).units_isCompact isCompact_Ô)

lemma principalIdele_mem_idelesUnitOff {x} : principalIdele x ∈ idelesUnitOff S ↔
  x ∈ S.unit K := by aesop

lemma exists_finset_cover_mulSupport_ideleAt {U} (h : IsOpen U) (e : 1 ∈ U) : ∃ T :
  Finset (FinPlace K), (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ :=
  (isCompact_idelesUnitOff_empty.diff h).elim_finite_subcover _
  (continuous_ideleAt · |>.isOpen_mulSupport) fun a b ↦ by
  simpa [ideleAt, ← val_inj, DFunLike.ext_iff] using (by grind : a ≠ 1)

/-- A closed subgroup H of the finite ideles contains a as soon as it contains, for every place
v, the idele with component a_v at v and 1 elsewhere. -/
lemma mem_of_locIdele_mem {H : Subgroup _} (h : IsClosed H.carrier) (ha : ∀ v,
  locIdele v (ideleAt v a) ∈ H) : a ∈ H := by_contra fun _ ↦
  (exists_finset_cover_mulSupport_ideleAt (isOpenMap_mul_left a⁻¹ _ h.isOpen_compl) (by
      simpa)).rec fun T ↦
  not_subset.2 ⟨a⁻¹ * ∏ v ∈ T ∪ (finite_idele_val_ne_one a).toFinset, locIdele v (ideleAt v a), by
  aesop (add simp [idelesUnitOff, prod_mem,
    (Finset.prod_eq_ite _ fun _ _ ↦ (ideleAt_locIdele_of_ne ·.symm _))])⟩

lemma locIdele_mem_idelesUnitOff {x} (h : Valued.v x.val = 1) {S} :
  locIdele v x ∈ idelesUnitOff S := by simp_all [← and_forall_ne v]

/-- Property of an element x of a field K: φ(x) > 0 for every ring homomorphism φ: K → ℝ. -/
def IsTotallyPositive x := ∀ φ : K →+* ℝ, 0 < φ x

/-- A homomorphism ψ with open kernel from the finite ideles of K to a commutative group is
trivial on the local units at all but finitely many finite places. -/
lemma eventually_unramified {C} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h : ψ.ker.IsOpen) :
    ∀ᶠ v in .cofinite, ∀ x, Valued.v x.val = 1 → ψ (locIdele v x) = 1 :=
  (exists_finset_cover_mulSupport_ideleAt h ψ.map_one).rec (·.finite_toSet.subset ∘ by
  simp [subset_def, -mem_idelesUnitOff]; grind [locIdele_mem_idelesUnitOff, ideleAt_locIdele_of_ne])

open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt
variable {K : _} [Field K] [NumberField K] (ψ : (𝔸f K)ˣ →* ℂˣ) (n : _ → ℤ) (a b :
  FinPlace K → ℂ) {s : ℝ}

/-- The character ψ of the finite ideles is the finite part of a Hecke character of type n: its
kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×. -/
def IsHeckeOfType [PlaceEmbedding K] := ψ.ker.IsOpen ∧ ∀ x, ψ (principalIdele x) * ∏ w,
  (Φ w x.val / ‖Φ w x‖) ^ n w = 1

/-- The condition that the finite idele character ψ is trivial on the local units at the finite
place v. -/
def CharUnramifiedAt v := ∀ u, Valued.v u.val = 1 → ψ (locIdele v u) = 1

/-- The function on finite places sending v outside S to the value of ψ at the local idele of
the chosen uniformiser at v, and v in S to 0. -/
def heckeCoeff S := indicator Sᶜ fun v ↦ (ψ (locIdele v (uniformizer v))).val

/-- The Euler product exp(−∑_v log(1 − a_v q_v^{−s})) over the primes of K, a function of real s
> 1, extended to s = 1 by the limit from the right. -/
def eulerProd := extendFrom (.Ioi 1) fun s : ℝ ↦ (-∑' v, (1 + -(a v * v.q ^ (-s : ℂ))).log).exp

/-- The family a has density l over primes of degree one: ∑ a_v q_v^{−s}, over v of prime norm,
converges and equals −l log(s − 1) + O(1) as s ↓ 1. -/
def HasPrimeDensity l := ∃ x, x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
  HasSum (fun v ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) (x s - l * (s - 1).log)

attribute [local simp] Nat.minFac_pos slitPlane_ne_zero dedekindZeta_residue_ne_zero
  LSeries.term_of_ne_zero' ne_zero_of_one_lt_re Real.rpow_neg cpow_neg

/-- For any finite set u of primes of K, the sum over v ∈ u of p_v⁻², with p_v the least prime
factor of q_v, is at most [K : ℚ]. -/
lemma sum_inv_minFac_sq_le_finrank (u : Finset (FinPlace K)) : ∑ v ∈ u, (v.q.minFac ^ 2 : ℝ)⁻¹ ≤
  finrank ℚ K := by
  have c {p : Ideal ℤ} [p.IsMaximal] (h : p ≠ ⊥) :
      #(IsDedekindDomain.primesOverFinset p (𝓞 K)) ≤ finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← sum_ramification_inertia_eq_finrank p, ← Set.ncard_coe_finset,
      IsDedekindDomain.coe_primesOverFinset h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_eq_sum_ones]
    exact sum_le_sum fun q _ ↦ mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)
  grw [sum_comp fun n ↦ (_ ^ 2)⁻¹, sum_le_sum fun n h ↦ nsmul_le_nsmul_left _ ((mem_image.1 h).rec
    fun v e ↦ by grw [card_le_card_of_injOn _ (fun w _ ↦ (IsDedekindDomain.coe_primesOverFinset
    (v.under ℤ).ne_bot _).ge ⟨w.isPrime, ⟨Ideal.ext (by
    simp_all [Int.cast_mem_ideal_iff, ← fun v : FinPlace K ↦ (v.asIdeal.under
    ℤ).absNorm_pow_inertiaDeg v.asIdeal,
                   (Nat.absNorm_under_prime _).pow_minFac (inertiaDeg_pos ..).ne'])
    ⟩⟩) asIdeal_injective.injOn, c (ne_bot _)]), ← smul_sum,
    image_subset_iff.2 fun v h ↦ mem_Ioo.2 ⟨(Nat.minFac_prime v.one_lt_q.ne').one_lt,
    le_sup (f := (·.q.minFac + 1)) h⟩, sum_Ioo_inv_sq_le] <;> bound

variable {a b} (ha : ∀ v, ‖a v‖ ≤ 1) {l l'}

lemma summable_absNorm_rpow (hs : 1 < s) : Summable (absNorm · ^ (-s) : Ideal (𝓞 K) → ℝ) :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne (by simp)).and
    (Ioc_mem_nhdsGT hs)).exists.elim fun t ⟨h, _, k⟩ ↦ ((summable_partition (fun _ ↦ by positivity)
    (by simp)).2 ⟨(Ring.HasFiniteQuotients.finite_absNorm_eq · |>.summable _),
    (@LSeriesSummable.of_re_le_re _ t s
    k ((right_ne_zero_of_mul h).imp_symm tsum_eq_zero_of_not_summable)).norm.congr fun _ ↦ by
    rw [tsum_congr (by rw [·.property])]; aesop⟩ : _)

include ha

lemma log_euler_factor_bounds {σ} (hσ : 1 ≤ σ) (hs : σ ≤
  s) v : let w := -(a v * v.q ^ (-s : ℂ)); ‖log (1 + w) - ite v.q.Prime w 0‖ ≤ 2 /
    v.q.minFac ^ 2 ∧ 1 + w ∈ slitPlane ∧ ‖log (1 + w)‖ ≤ 2 * v.q ^ (-σ) := by
  intro w
  have H {t} (h : t ≤ s) : ‖w‖ ≤ v.q ^ (-t) := by
    have positive : 0 < (v.q : ℝ) := Nat.cast_pos.mpr v.q_bounds.2.2.2
    change ‖-(a v * (v.q : ℂ) ^ (-(s : ℂ)))‖ ≤ _
    rw [norm_neg, Complex.norm_mul, ← Complex.ofReal_natCast,
      norm_cpow_eq_rpow_re_of_pos positive]
    simp only [Complex.neg_re, Complex.ofReal_re]
    calc
      _ ≤ 1 * (v.q : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right (ha v) (Real.rpow_nonneg positive.le _)
      _ ≤ _ := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast v.q_bounds.2.2.1) (neg_le_neg h)
  have g := by simpa using H (hσ.trans hs)
  have h := g.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  refine ⟨?_, by grind [mem_slitPlane_of_norm_lt_one, norm_log_one_add_half_le_self, norm_nonneg]⟩
  split
  · rename_i prime
    grw [norm_log_one_add_sub_self_le, g, h]
    · rw [prime.minFac_eq, div_eq_mul_inv]
      rw [inv_pow]
      calc
        ((v.q : ℝ) ^ 2)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ * 2⁻¹ = ((v.q : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ 2 * ((v.q : ℝ) ^ 2)⁻¹ :=
          le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
    all_goals
      first
      | exact inv_nonneg.mpr (by linarith : 0 ≤ 1 - ‖w‖)
      | linarith
  · grw [sub_zero, norm_log_one_add_half_le_self, g, ← v.q.minFac_sq_le_self]
    all_goals
      first
      | exact v.q_bounds.2.2.2
      | assumption
      | (norm_num at h ⊢; linarith)
      | solve | norm_num
      | simp only [Nat.cast_pow]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (by positivity))

/-- If |a_v| ≤ 1 and s > 1, the series ∑_v log(1 − a_v q_v^{−s}) converges, its sum is
continuous at s, and `eulerProd` at s is the exponential of minus this sum. -/
@[local simp] lemma eulerProd_eq_exp (hs : 1 <
  s) : let l (s : ℝ) v := log (1 + -(a v * v.q ^ (-s : ℂ)))
  eulerProd a s = exp (-∑' v, l s v) ∧ Summable (l s) ∧ ContinuousAt (-∑' v, l · v) s := by
  have ⟨σ, h, h'⟩ := exists_between hs
  choose _ A B using (log_euler_factor_bounds (s := ·) ha h.le)
  have factors (v : FinPlace K) : Continuous (fun s : ℝ ↦ 1 + -(a v * (v.q : ℂ) ^ (-(s : ℂ)))) := by
    have positive : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v.q_bounds.2.1
    have power := (continuous_const_cpow' positive).comp
      ((Complex.continuous_ofReal : Continuous (fun x : ℝ ↦ (x : ℂ))).neg)
    exact continuous_const.add (continuous_const.mul power).neg
  refine (fun C ↦ ⟨extendFrom_eq (subset_closure hs) (tendsto_inf_left C.cexp), .of_norm_bounded ?S
    (B s h'.le), C⟩) (tendsto_tsum_of_dominated_convergence ?S
    (fun v ↦ (factors v).continuousAt.clog (A s h'.le v)) (.mono (le_mem_nhds h') B)).neg
  apply ((summable_absNorm_rpow h).comp_injective asIdeal_injective).mul_left

/-- If |a_v| ≤ 1 for all primes v of K and s > 1 is real, the Euler product ∏_v (1 − a_v
q_v^{−s})^{−1} converges unconditionally to the value of `eulerProd` for a at s. -/
lemma hasProd_eulerProd (hs : 1 < s) : HasProd (fun v ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹)
  (eulerProd a s) := by simpa [exp_neg, *] using! (hasProd_of_hasSum_log
  (by simp [log_euler_factor_bounds ha hs.le, -cpow_neg]) (eulerProd_eq_exp ha hs).2.1.hasSum).inv₀

/-- For |a_v| ≤ 1, Q finite and P(s) = ∏_{w∈Q}(1 − a_w q_w^{−s}): P is analytic at the real
point 1, P(1) ≠ 0, and for real s > 1 putting the coefficients at Q to zero multiplies the
Euler product by P(s). -/
lemma eulerProd_erase Q : let P s := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
  AnalyticAt ℝ (P ∘ ofReal) 1 ∧ P 1 ≠ 0 ∧ ∀ s > 1, eulerProd (indicator Qᶜ a) s = eulerProd a s * P
    s := by
  intro P
  have analyticFactor (w : FinPlace K) :
      AnalyticAt ℂ (fun z : ℂ ↦ 1 - a w * (w.q : ℂ) ^ (-z)) 1 := by
    have slit : (w.q : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_natCast, ofReal_mem_slitPlane]
      exact Nat.cast_pos.mpr w.q_bounds.2.2.2
    exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id.neg slit))
  have analyticProduct : AnalyticAt ℂ P 1 := by
    change AnalyticAt ℂ (fun z : ℂ ↦ ∏ w ∈ Q, (1 - a w * (w.q : ℂ) ^ (-z))) 1
    induction Q using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, not_false_eq_true, Finset.prod_empty] using
        (analyticAt_const (v := (1 : ℂ)) (x := (1 : ℂ)))
    | insert w Q hw ih =>
      simp only [Finset.prod_insert hw]
      exact (analyticFactor w).mul ih
  refine ⟨.comp (analyticProduct.restrictScalars (𝕜' := ℂ)) (ofRealCLM.analyticAt 1), ?_, ?_⟩
  · exact prod_ne_zero_iff.2 fun w _ ↦
      slitPlane_ne_zero (log_euler_factor_bounds ha le_rfl le_rfl w).2.1
  · intro s hs
    have eraseBound v : ‖indicator Qᶜ a v‖ ≤ 1 := by
      by_cases hv : v ∈ Q <;> simp [indicator, hv, ha]
    exact ((hasProd_eulerProd eraseBound hs).unique
      ((hasProd_eulerProd ha hs).congr_cofinite₀ (s := Q) (by
        simp [sub_eq_add_neg, log_euler_factor_bounds ha hs.le, -cpow_neg]) (by aesop))).trans
      (by aesop)

/-- If |a_v| ≤ 1 and (s − 1)^l times the Euler product of a tends to some c ≠ 0 as real s ↓ 1, then
a has density l over the primes of degree one. -/
lemma hasPrimeDensity_of_tendsto {c} (hc : c ≠ 0) (h : Tendsto (fun s ↦ (s - 1) ^ l * eulerProd a s)
  (𝓝[>] 1) (𝓝 c)) : HasPrimeDensity a l := by
  let L (s : ℝ) (v : FinPlace K) := log (1 + -(a v * v.q ^ (-s : ℂ)))
  let Q (s : ℝ) : ℂ := (s - 1).log * l - ∑' v, L s v
  let E (s : ℝ) (v : FinPlace K) := L s v - ite v.q.Prime (-(a v * v.q ^ (-s : ℂ))) 0
  have expEq (s : ℝ) (hs : 1 < s) : (s - 1 : ℂ) ^ l * eulerProd a s = exp (Q s) := by
    have positive : 0 < s - 1 := sub_pos.mpr hs
    change (s - 1 : ℂ) ^ l * eulerProd a s = exp ((s - 1).log * l - ∑' v, L s v)
    have input : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [input, cpow_def_of_ne_zero (ofReal_ne_zero.mpr positive.ne'),
      ← ofReal_log positive.le, (eulerProd_eq_exp ha hs).1, exp_sub, div_eq_mul_inv]
    rw [exp_neg]
  have limit : Tendsto (fun s ↦ exp (Q s) / c) (𝓝[>] 1) (𝓝 1) := by
    simpa only [div_self hc] using
      ((tendsto_nhdsWithin_congr (g := fun s ↦ exp (Q s)) expEq) h).div_const c
  have ⟨b, hb, slit⟩ := (nhdsGT_basis_Ioc 1).mem_iff.mp
    (limit (isOpen_slitPlane.mem_nhds (by simp)))
  let B (s : ℝ) := log (exp (Q s) / c)
  have C : ContinuousOn Q (.Ioc 1 b) := by
    refine ContinuousOn.sub (by fun_prop (disch := grind)) fun s (hs : s ∈ Ioc 1 b) ↦ ?_
    apply tendsto_inf_left
    have continuity := (eulerProd_eq_exp ha hs.1).2.2.neg
    change Tendsto (fun t ↦ -(-∑' v, L t v)) (𝓝 s) (𝓝 (-(-∑' v, L s v))) at continuity
    simpa only [neg_neg] using continuity
  have continuousB : ContinuousOn B (.Ioc 1 b) := (C.cexp.div_const c).clog slit
  have expDifference (s : ℝ) (hs : s ∈ Ioc 1 b) : exp (Q s - B s) = c := by
    change exp (Q s - log (exp (Q s) / c)) = c
    rw [exp_sub, exp_log (slitPlane_ne_zero (slit hs))]
    field_simp [exp_ne_zero _]
  have constantDifference (s : ℝ) (hs : s ∈ Ioc 1 b) : Q s - B s = Q b - B b :=
    isCoveringMap_exp.constOn_of_comp isPreconnected_Ioc (C.fun_sub continuousB)
      (fun t ht u hu ↦ Subtype.ext ((expDifference t ht).trans (expDifference u hu).symm))
      hs ⟨hb, le_rfl⟩
  have majorant : Summable (fun v : FinPlace K ↦ (2 : ℝ) / v.q.minFac ^ 2) := by
    simpa only [division_def] using
      (summable_of_sum_le (fun v ↦ by positivity) sum_inv_minFac_sq_le_finrank).mul_left (2 : ℝ)
  have estimate (s : ℝ) (hs : 1 ≤ s) (v : FinPlace K) :
      ‖E s v‖ ≤ 2 / v.q.minFac ^ 2 := (log_euler_factor_bounds ha le_rfl hs v).1
  have boundedError : (fun s : ℝ ↦ ∑' v, E s v) =O[𝓝[>] 1] (1 : ℝ → ℝ) :=
    IsBoundedUnder.isBigO_one ℝ ⟨_, eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦
      tsum_of_norm_bounded majorant.hasSum (estimate s hs.le)⟩
  have boundedBranch : (fun s ↦ Q b - B b + B s) =O[𝓝[>] 1] (1 : ℝ → ℝ) :=
    ((limit.clog (by simp)).const_add _).isBigO_one ℝ
  refine ⟨_, boundedError.add boundedBranch, ?_⟩
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Ioc 1 b from Ioc_mem_nhdsGT hb] with s hs
  have values := ((majorant.of_norm_bounded (estimate s hs.1.le)).hasSum.sub
    (eulerProd_eq_exp ha hs.1).2.1.hasSum)
  convert values using 1
  · funext v
    by_cases hv : v.q.Prime <;> simp [E, L, hv]
  · have equality := constantDifference s hs
    change (∑' v, E s v) + (Q b - B b + B s) - l * (s - 1).log = _
    simp only [Q] at equality
    linear_combination -equality + (mul_comm ((s - 1).log : ℂ) l)

open Real

/-- If |a_v| ≤ 1 for all v and s ≥ σ ≥ 2 are real, the Euler product with coefficients a is
non-zero at s, and the logarithm of its modulus has absolute value at most 2[K:ℚ]·2^{2−σ}. -/
lemma abs_log_norm_eulerProd_le {σ} (hσ : 2 ≤ σ) (hs : σ ≤ s) :
    eulerProd a s ≠ 0 ∧ |‖eulerProd a s‖.log| ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
  have hs1 : 1 < s := by linarith
  rw [(eulerProd_eq_exp ha hs1).1]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Real.log_exp, neg_re, abs_neg]
  grw [abs_re_le_norm, le_of_tendsto' (eulerProd_eq_exp ha (by bound)).2.1.hasSum.norm]; intro
  grw [← sum_inv_minFac_sq_le_finrank, mul_sum, sum_mul, norm_sum_le_of_le]; intro v
  have positive : (0 : ℝ) < v.q := Nat.cast_pos.mpr v.q_bounds.2.2.2
  grw [← @rpow_le_rpow_of_nonpos _ v.q, (log_euler_factor_bounds ha _ hs _).2.2, Nat.minFac_le,
    rpow_sub]
  all_goals
    first
    | assumption
    | exact v.q_bounds.2.2.2
    | exact pow_pos (Nat.cast_pos.mpr (Nat.minFac_pos _)) _
    | linarith
    | solve
      | simp only [Nat.ofNat_le_cast]
        grind [v.q_bounds]
    | rw [Real.rpow_neg positive.le]
      field_simp [positive.ne', (Real.rpow_pos_of_pos positive σ).ne']
      ring_nf
      intro _
      simp only [Real.rpow_two, le_refl]

omit ha

/-- Euler product: for χ multiplicative on the ideals of 𝓞_K with |χ| ≤ 1 and real s > 1, the
series ∑ χ(I) N(I)^{−s} converges to the Euler product with coefficients χ(v). -/
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I ↦ χ I * I.absNorm ^ (-s : ℂ)) (eulerProd (χ ·.asIdeal) s) := by
  use (Summable.hasSum_iff ?S).2 (eq_of_mul_inv_eq_one ((tendsto_nhds_unique (((hasProd_eulerProd
    (hχ ·.asIdeal) hs).inv₀ (by simp [*])).const_mul _) (.congr (HasSum.tsum_eq <| ·.cons_induction
    (by simpa using (?S).hasSum) fun v T n H ↦ ?_) (tendsto_tsum_of_dominated_convergence (f := fun
    T I ↦ ite (∀ v ∈ T, ¬v.asIdeal ∣ I) (χ I * I.absNorm ^ (-s : ℂ)) 0) (?S).norm (fun I ↦
    ?_) (.of_forall
    (by grind [norm_zero]))))).trans (tsum_ite_eq ⊤ 1)))
  · exact (summable_absNorm_rpow hs).of_norm_bounded (by grw [norm_mul_le, hχ]; simp)
  · rw [prod_cons, inv_inv, mul_left_comm, one_sub_mul]
    use (H.sub (((mul_right_injective₀ v.ne_bot).hasSum_iff (by grind [dvd_def])).1 ((H.mul_left
      _).congr_fun (by simp [Prime.dvd_mul, prime, natCast_mul_cpow,
      prime_dvd_prime_iff_eq]; grind [asIdeal_inj])))).congr_fun fun _ ↦ (sub_sub_self ..).symm
  · split
    · simp_all [← one_eq_top, (prime _).not_dvd_one]
    · cases (ideal_ne_top_iff_exists (RingOfIntegers.not_isField K) I).1 ‹_›
      use tendsto_atTop_of_eventually_const (i₀ := {‹_›}) (by grind [dvd_iff_le])

lemma HasPrimeDensity.sum {ι} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ} (h : ∀ i,
  HasPrimeDensity (a i) (l i)) : HasPrimeDensity (∑ i, w i * a i ·) (∑ i, w i * l i) := ⟨_,
  .sum fun i _ ↦ (h i).choose_spec.1.const_mul_left _, .mono (.all (h · |>.choose_spec.2)) fun _ h ↦
  by simpa [sum_mul, mul_sub, mul_assoc] using hasSum_sum fun _ _ ↦ (h _).mul_left _⟩

lemma HasPrimeDensity.re_le_re : HasPrimeDensity a l → HasPrimeDensity b l' → (∀ᶠ v in cofinite,
  v.q.Prime → (a v).re ≤ (b v).re) → l.re ≤ l'.re | ⟨_, X, h⟩, ⟨_, Y, k⟩, e => not_lt.1 (fun H ↦
  not_isBoundedUnder_of_tendsto_atTop (.add_atTop (continuousWithinAt (by fun_prop (disch := simp)))
  ((tendsto_log_nhdsGT_zero.comp (sub_self (1 : ℝ) ▸ map_subRight_nhdsGT.le)).const_mul_atBot_of_neg
  (sub_neg.2 H))) ((Y.sub X).isBoundedUnder_le.mono_le (h.mp (k.mono fun s k h ↦ (add_left_mono
  (sum_le_hasSum e.toFinset (by
    intro v hv
    have comparison : v.q.Prime → (a v).re ≤ (b v).re := by
      by_contra contrary
      exact hv ((Set.Finite.mem_toFinset _).mpr contrary)
    by_cases prime : v.q.Prime
    · have base_nonnegative : (0 : ℝ) ≤ v.q := Nat.cast_nonneg _
      simp only [ite_eq_left prime, sub_re, sub_nonneg, ← ofReal_natCast,
        ← ofReal_neg, ← ofReal_cpow base_nonnegative, Complex.mul_re, ofReal_re,
        ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (comparison prime) (Real.rpow_nonneg base_nonnegative (-s))
    · simp [prime])
  (hasSum_re (k.sub h)))).trans (.trans (by
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Function.comp_apply]
    bound) (re_le_norm _))))))

lemma hasPrimeDensity_const c : HasPrimeDensity (fun _ : FinPlace K ↦ c) c := by simpa using
  (HasPrimeDensity.sum ![c] fun _ ↦
  hasPrimeDensity_of_tendsto (by simp) (by simp) (tendsto_sub_one_mul_dedekindZeta_nhdsGT K |>
  tendsto_nhdsWithin_congr fun s h ↦ congrArg₂ _ (cpow_one _).symm (((hasSum_eulerProd 1 (by simp)
  h).tsum_fiberwise absNorm).congr_fun fun _ ↦ by rw [tsum_congr (by rw [·.property])]; aesop
    ).tsum_eq))

/-- A number field K has infinitely many primes of degree one, that is, finite places w whose
absolute norm q_w is a prime number. -/
lemma frequently_prime_q : ∃ᶠ w : FinPlace K in cofinite, w.q.Prime :=
  ((hasPrimeDensity_const 1).re_le_re (hasPrimeDensity_const 0) <| ·.mp (by simp)).mt (by simp)

/-- For an extension L/K of number fields and c ∈ ℂ, the family v ↦ c·#{w above v : q_w = q_v}
has density c over the primes of degree one of K, in the sense of `HasPrimeDensity`. -/
lemma hasPrimeDensity_card_degree_one L [Field L] [NumberField L] [Algebra K L] c :
    HasPrimeDensity (fun v ↦ c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard) c := by
  obtain ⟨remainder, hb, h⟩ := @hasPrimeDensity_const L _ _ c
  refine ⟨remainder, hb, h.mono fun s hs ↦ ?_⟩
  convert! hs.tsum_fiberwise (·.below K)
  · erw [← ite_zero_mul, mul_right_comm, ← nsmul_eq_mul', ← tsum_const, tsum_congr,
      (inclusion_injective _).tsum_eq]
    · simp only [cpow_neg, ite_mul, zero_mul, Function.support_subset_iff, ne_eq, ite_eq_right_iff,
        mul_eq_zero, inv_eq_zero, cpow_eq_zero_iff, Nat.cast_eq_zero, absNorm_eq_zero_iff,
        ofReal_eq_zero, not_imp, not_or, not_and, Decidable.not_not, Set.mem_range, Subtype.exists,
        mem_ofPred_eq, and_imp, Subtype.forall, Set.mem_preimage, mem_singleton_iff,
        Subtype.mk.injEq, exists_prop, exists_eq_right]
      rintro w ⟨⟩ p - _
      exact ⟨rfl, .symm (p.pow_eq_iff.1 (absNorm_pow_inertiaDeg (under ..) _)).1⟩
    · exact fun _ hw ↦ hw.1
    · intro w
      exact congrArg (fun q : ℕ ↦ (if Nat.Prime q then c else 0) * (q : ℂ) ^ (-s : ℂ))
        w.property.2.symm

end

end GRH
