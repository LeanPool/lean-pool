/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Density
public import LeanPool.OrdinaryChowla.Lift.Finish
public import LeanPool.OrdinaryChowla.Lift.Process
public import LeanPool.OrdinaryChowla.Paths.PrimeIteration

/-! # The scalar synchronization theorem for prescribed labelled edges -/

@[expose] public section

/-! ## One common polynomial loss for all three conclusions -/

section

namespace Chowla.Lift

noncomputable section

variable {k : ℕ} {δ K Y Q H t : ℝ}

theorem density_retained (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < degree δ ∧ δ ^ 1024 ≤ K * retained k (degree δ) := by
  obtain ⟨c, hc, h⟩ := degree_lower
  have hr := residueCost_pos hk
  refine ⟨(2 * residueCost k) ^ 2 / c ^ 4, by positivity, ?_⟩
  intro δ hδ hu
  have hd := h δ hδ hu
  refine ⟨(by positivity : 0 < c * δ ^ 256).trans_le hd, ?_⟩
  rw [retained_eq, div_mul_div_comm, mul_comm (c ^ 4), mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [show δ ^ 1024 * c ^ 4 = (c * δ ^ 256) ^ 4 by
    rw [mul_pow, ← pow_mul, mul_comm]]
  exact pow_le_pow_left₀ (by positivity) hd 4

/-- Polynomial loss accounting for the location estimate and the input bound. -/
def polynomialCost (k : ℕ) (K : ℝ) :=
  (2 * cost k) ^ 5 * (1 + (1 + 2 * locationCost * K) * 4 ^ k)

theorem density_costs (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : δ ^ 1024 ≤ K * retained k t) :
    maxDen k t ≤ K / δ ^ 1024 ∧ errorBound k t ≤ polynomialCost k K / δ ^ 1024 := by
  have hb := maxDen_pos hk ht
  have hμ := retained_pos hk ht
  have h1 : δ ^ 1024 ≤ 1 := pow_le_one₀ hδ.le hδ'
  have h2 : δ ^ 1024 / retained k t ≤ K := (div_le_iff₀ hμ).mpr h
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ maxDen k t * (K * retained k t) := mul_le_mul_of_nonneg_left h hb.le
      _ = K * t ^ 2 := by unfold retained; field_simp
      _ ≤ K := mul_le_of_le_one_right hK.le (pow_le_one₀ ht.le ht')
  have hl := locationCost_pos
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * locationCost)
  rw [le_div_iff₀ (by positivity)]
  unfold errorBound errorCost polynomialCost gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  have h4 : (1 + 2 * locationCost / retained k t) * δ ^ 1024 ≤ 1 + 2 * locationCost * K := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add h1 h3
  rw [add_mul, one_mul, mul_right_comm _ ((4 : ℝ) ^ k)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable {α : Type*} {E : Edges α} {V : Finset α} {X φ : α → ℝ} {P : Finset ℕ}
  {B C μ B' C' μ' : ℝ}

theorem Synchronized.weaken
    (h : Synchronized E V X φ P k Y Q H B C μ)
    (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hH : 0 ≤ H)
    (hb : B ≤ B') (hc : C ≤ C') (hμ : μ' ≤ μ) :
    Synchronized E V X φ P k Y Q H B' C' μ' := by
  obtain ⟨S, b, z, hb0, hb1, hs, he, hz, hp⟩ := h
  refine ⟨S, b, z, hb0, hb1.trans hb, hs, le_trans ?_ he, hz.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  intro x hx
  obtain ⟨a, ha⟩ := hp x hx
  exact ⟨a, ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Uniform power 1024. Its multiplicative constant is independent of Y, Q,
the phases and the graph. -/
theorem polynomial (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {α : Type*} {E : Edges α} {V : Finset α}
      {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ},
      0 < Y → 0 < Q → 0 < H → 0 < δ → δ ≤ 1 →
      Synchronized E V X φ P k Y Q H (maxDen k (degree δ))
        (errorBound k (degree δ)) (retained k (degree δ)) →
      Synchronized E V X φ P k Y Q H (A / δ ^ 1024) (A / δ ^ 1024) (δ ^ 1024 / A) := by
  obtain ⟨K, hK, h⟩ := density_retained hk
  let A := max 1 (max K (polynomialCost k K))
  have ha : 1 ≤ A := le_max_left _ _
  have hka : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hca : polynomialCost k K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, ha, ?_⟩
  intro α E V X φ P Y Q H δ hy hq hh hd hd' hsync
  obtain ⟨ht, hμ⟩ := h δ hd hd'
  obtain ⟨hb, hc⟩ := density_costs hk hd hd' hK ht (degree_le_one hd hd') hμ
  exact hsync.weaken hy.le hq.le hh.le
    (hb.trans (div_le_div_of_nonneg_right hka (by positivity)))
    (hc.trans (div_le_div_of_nonneg_right hca (by positivity)))
    ((div_le_iff₀ (zero_lt_one.trans_le ha)).mpr (hμ.trans (by
      rw [mul_comm _ A]
      exact mul_le_mul_of_nonneg_right hka (retained_pos hk ht).le)))

end
end Chowla.Lift

end

/-! ## Uniformity of the cluster radii and their packing costs -/

section

namespace Chowla.Lift

open Filter Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

/-- Purely numerical radii. They depend only on the degree. -/
def enlarge (k : ℕ) (C : ℝ) := 6 * (2 : ℝ) ^ k * C

/-- Radius after the two enlargements used by one covering argument. -/
def coverRadius (k : ℕ) (C : ℝ) := enlarge k (enlarge k C)

/-- Sequence of radii obtained by iterating the covering bound. -/
def geometricRadius (k : ℕ) : ℕ → ℝ
  | 0 => enlarge k (1 / 10)
  | i + 1 => coverRadius k (coverRadius k (geometricRadius k i))

theorem geometricRadius_eq {α : Type*} (F : Frame α) (i : ℕ) :
    F.radii (baseRadius F) i = geometricRadius F.d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ, ih]
    rfl

/-- Uniform cost of the covering step at the largest required radius. -/
def coverCost (k : ℕ) :=
  let C := geometricRadius k 11
  let R := coverRadius k C
  4 * Clusters.width C * (Clusters.width (2 * R)) ^ 2 * Clusters.width R

/-- Allowance for moving a point within a covering cluster. -/
def moveCost (k : ℕ) := 2 * moveConst (coverRadius k (geometricRadius k 11))

/-- Cost of enforcing separation after the final enlargement. -/
def separationCost (k : ℕ) :=
  6 * ((2 : ℝ) ^ k) ^ 2 * enlarge k (coverRadius k (geometricRadius k 11))

/-- All three fixed constants are absorbed by a threshold independent of the
location set, the dyadic interval and the chosen frequencies. -/
theorem eventually_sized {k : ℕ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} (F : Frame α), F.d = k → L ≤ F.Q → L ≤ F.N →
      F.Q ^ (3 * F.d) ≤ F.H → ∀ σ θ, F.weak ≤ σ → F.weak ≤ θ → θ ≤ 1 → Sized F σ θ := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (separationCost k),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10000)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually
      (eventually_ge_atTop (coverCost k : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually
      (eventually_ge_atTop (moveCost k : ℝ))] with L hl hq hbig hc hm
  intro α F hd hQ hN hH σ θ hσ hθ hu
  subst k
  have hL := zero_le_one.trans hl
  have hn := hl.trans hN
  have hr := Real.rpow_le_rpow hL hN (by norm_num : (0 : ℝ) ≤ 9 / 10)
  have h1 : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10) := by
    rw [geometricRadius_eq]
    exact hc.trans hr
  have h2 : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10) := by
    rw [geometricRadius_eq]
    have hm' : (moveCost F.d : ℝ) ≤ F.N ^ ((9 : ℝ) / 10) := hm.trans hr
    unfold moveCost at hm'
    push_cast at hm'
    exact hm'
  refine ⟨F.ready_of_height (F.le_grow (by norm_num)) hn ?_ hH ?_
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))) hσ hθ hu, h1, h2⟩
  · exact hbig.trans (Real.rpow_le_rpow hL hN (by norm_num : (0 : ℝ) ≤ 3 / 10000))
  rw [geometricRadius_eq]
  exact (hq.trans_le hQ).trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ F.hQ (show 1 ≤ F.d from hk))

end
end Chowla.Lift

end

/-! ## Iterating the scalar lift and descending to the prescribed frequencies -/

section

namespace Chowla.Lift

open Filter Finset Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α} {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ} {k : ℕ}

/-- All steps use the same side, degree, and path thresholds. -/
def LiftParams (N δ : ℝ) :=
  Round N (side arithmeticConst (δ / 8) / 2) (floorDeg arithmeticConst (δ / 8) (cutoff δ) / 2)
    (cutoff δ) (beta arithmeticConst (δ / 8) (cutoff δ) / 2)

/-- Supply guaranteed by a strong step at density `δ`. -/
def strong (δ : ℝ) :=
  supply (side arithmeticConst (δ / 8) / 2) (beta arithmeticConst (δ / 8) (cutoff δ) / 2)

theorem eventually_params : ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    N ^ (-densityGap) ≤ δ → LiftParams N δ := by
  have hg : densityGap * 1557 < 1 / 20000 := by unfold densityGap; norm_num
  filter_upwards [eventually_stage arith_ge cut_pos cut_small.1 hg] with N hN
  intro δ hd hd' hl
  exact hN (δ / 8) 0 (by positivity) (by linarith) le_rfl (by linarith) (by linarith)

theorem iterate (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hsym : Balanced E) (hH : 0 < H)
    (hφ : Phase E φ k (1 / (10 * H)))
    (hP : 0 < P.card) (hn : (rounds Y : ℝ) * stageLoss P.card ≤ totalLoss P.card)
    (hseed : Sized (frame hp k hH φ) (cutoff δ) (strong δ))
    (hparams : LiftParams P.card δ)
    (hprep : Prepared Y P E (δ / 8) (cutoff δ) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Progress (frame hp k hH φ) (cutoff δ) (strong δ) (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ / 8) (cutoff δ) U' W' V' := by
  have hs := cutoff_bounds hd hd'
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ / 8) hs.1
  let F := frame hp k hH φ
  let T := Progress F (cutoff δ) (strong δ)
  have hi : T 0 E := Progress.initial hseed (frame_respects hp hH hφ)
  have hsub : ∀ ⦃i G L⦄, T i G → L ≤ G → T i L :=
    fun _ _ _ ht he => Progress.sub ht he
  have hstep := hprep.iterate hp hsym hP T hi hsub (rounds Y) hn
  suffices h : ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ T (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ / 8) (cutoff δ) U' W' V' by
    obtain ⟨G, hG, _, ht, hr⟩ := h
    exact ⟨G, hG, ht, hr⟩
  apply hstep
  intro j _ G hG hsym' ht U' W' V' hr
  exact Progress.advance ht hk hsym' (hp.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hparams

theorem descend (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hparams : LiftParams P.card δ) (hdeg : (P.card : ℝ) ^ (-(1 : ℝ) / 10) ≤ degree δ)
    (ht : Terminal.{u} Y Q P k) (G : Edges α) (hle : G ≤ E)
    (hpr : Progress (frame hp k (zero_lt_one.trans_le hH) φ) (cutoff δ) (strong δ) (rounds Y) G)
    (hr : Paths.Ready Y P G (δ / 8) (cutoff δ) U W V) :
    Synchronized E univ X φ P k Y Q (1 / (10 * H)) (maxDen k (degree δ))
      (errorBound k (degree δ)) (retained k (degree δ)) := by
  have hs := (cutoff_bounds hd hd').1
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ / 8) hs
  have hle' := side_le_one arith_ge (by positivity : 0 < δ / 8) (by linarith)
  obtain ⟨m, ψ, hm, hψ, hphase⟩ := hpr.final
  apply Synchronized.larger (U := V 4) _ hle (subset_univ _)
  unfold LiftParams Round at hparams
  exact ht (hp.sub hle) hH hphase hm hψ hr.design (by linarith)
    hparams.small hs (half_pos hb) hdeg

end
end Chowla.Lift

end

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

/-- A simultaneously synchronized subset with polynomial dependence on δ.
Each vertex has its own numerator. The denominator and the real coefficient
are common to the entire set, and the count is in the original graph. -/
def Scalar (Y Q H δ A : ℝ) (k : ℕ) {α : Type*} [Fintype α]
    (E : Edges α) (X φ : α → ℝ) : Prop :=
  Synchronized E univ X φ (dyadicPrimes Q) k Y Q (1 / (10 * H))
    (A / δ ^ 1024) (A / δ ^ 1024) (δ ^ 1024 / A)

universe u

/-- Quantitative scalar frequency synchronization. The dyadic label set consists
of all primes Q ≤ p < 2Q, and the edge set may use any subset of the labels.
The hypothesis on Dirichlet L-functions enters only through the estimates for
those prime labels. -/
theorem scalar (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {X φ : α → ℝ} {H δ : ℝ},
        Positions E X P Y Q → Balanced E → Q ^ (3 * k) ≤ H →
        (P.card : ℝ) ^ (-densityGap) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
        Phase E φ k (1 / (10 * H)) → Scalar Y Q H δ A k E X φ := by
  obtain ⟨A, hA, hpoly⟩ := polynomial.{u} hk
  refine ⟨A, hA, ?_⟩
  have hg : densityGap * 512 < 1 / 40000 := by unfold densityGap; norm_num
  filter_upwards [eventually_scale hGRH,
    Paths.eventually_ready.{u} hGRH cut_pos hg,
    Real.tendsto_log_atTop.eventually (eventually_sized.{u} hk),
    eventually_counts hGRH eventually_params, eventually_counts hGRH eventually_degree,
    eventually_terminal.{u} hGRH hk] with Y hscale hprep hsized hparams hdeg ht
  intro Q hQ hu P α inst dec ne E X φ H δ hp hsym hH hd hd' he hφ
  have hs := hscale Q hQ hu
  have hδ := (Real.rpow_pos_of_pos hs.npos _).trans_le hd
  have hH' := (one_le_pow₀ hp.hQ).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hδ8 : 0 < δ / 8 := by positivity
  have hD : (P.card : ℝ) ^ (-densityGap) ≤ 8 * (δ / 8) := by linarith
  have hcount : 8 * (δ / 8) * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ := by
    rw [show 8 * (δ / 8) = δ by ring]
    exact he
  obtain ⟨hP, hn, hprep'⟩ := hprep Q hQ hu
  obtain ⟨U, W, V, hinit⟩ := hprep' hp hsym hδ8 (by linarith) (J := 0) le_rfl
    (by linarith) hD hcount
  have hpar := hparams Q hQ hu δ hδ hd' hd
  have hseed : Sized (frame hp k hH0 φ) (cutoff δ) (strong δ) := by
    unfold LiftParams Round at hpar
    exact hsized (frame hp k hH0 φ) rfl hs.log_q hs.log_n hH (cutoff δ) (strong δ)
      hpar.start hpar.strong hpar.fraction
  obtain ⟨G, hle, hpr, U', W', V', hr⟩ := iterate hk hδ hd' hp hsym hH0 hφ hP hn hseed hpar hinit
  have hs' := descend hδ hd' hp hH' hpar (hdeg Q hQ hu δ hδ hd' hd) (ht Q hQ hu) G hle hpr hr
  exact hpoly hp.ypos hp.qpos (by positivity) hδ hd' hs'

end
end Chowla.Lift
