/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.CapSupersolutions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail
public import LeanPool.SolaUnique.Library.DMOP.Products.Ball
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FromCaps

/-!
# The superharmonic witness and its lower bound

Existence for the tail formulation gives the positive comparison witness.
The lower Wolff estimate applies to its Riesz measure on the ball.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### The superharmonic witness -/

/-- On a ball `B = B(c, ρ)`: for `2 < p < n`, a structural strictly
monotone field `b` on `B` and a finite regular positive measure `μ` on `B`, some nonnegative
superharmonic `w` on `B` has Riesz measure `μ`, a weak gradient `G` in `W^{1,1}_loc(B)`, and all
positive caps in `W^{1,p}_0(B)`. The witness is the superharmonic envelope of the positive DMOP
solution of `-div b(x, Du) = μ`, `u = 0` on `∂B`. -/
theorem KB2_isBounded_ball {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {c : Fin n → ℝ} {ρ : ℝ}
    (hball : (Ω : Set (Fin n → ℝ)) = euclidBall c ρ) :
    Bornology.IsBounded (Ω : Set (Fin n → ℝ)) :=
  (Metric.isBounded_closedBall (x := c) (r := ρ)).subset fun y hy => by
    rw [hball] at hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (PLaplace.norm_le_len _).trans (le_of_lt (show len (y - c) < ρ from hy))

/-- The DMOP field hypotheses with `k₀ = 0` from the structure conditions. -/
theorem KB2_field {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Ω p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η)) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ (fun _ => (0 : ℝ)) x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (b x z) z ∧
        len (b x z) ≤ Λ * ((fun _ => (0 : ℝ)) x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (b x z - b x y) (z - y) := by
  filter_upwards [hb.2.2, hm] with x h1 h2
  exact ⟨le_rfl, fun z => ⟨(h1 z).1, by simpa using (h1 z).2⟩, h2⟩

/-- Steps 1–3 with the data of the fixed DMOP witness: the capacitary decomposition
`(μd, μp, μm)` of `μ`, the tail solution `(u, G, U)`, and its superharmonic envelope `w`, with
`w = u` and `G'' = G` a.e. -/
theorem KB2_witness_data (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (c : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hball : (Ω : Set (Fin n → ℝ)) = euclidBall c ρ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure ↥(Problem.dirichlet.carrier Ω)) (hb : Positive.StructureOn Ω p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hreg : μ.Regular) (hfin : IsFiniteMeasure μ) (hn2 : 2 ≤ n)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp1 : 1 < p) :
    ∃ (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) (u : (Fin n → ℝ) → ℝ)
      (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
      (G'' : (Fin n → ℝ) → (Fin n → ℝ)),
      IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ.toSignedMeasure μd μp μm ∧
      DMOP.IsTail hn2 Ω hΩb p hp1 b μd μp μm u G U ∧
      Positive.IsSuperharmonic Ω p b (fun x => ⨆ r : {r : ℝ // 0 < r},
        essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) ∧
      (∀ x ∈ (Ω : Set (Fin n → ℝ)), 0 ≤ (fun x => ⨆ r : {r : ℝ // 0 < r},
        essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x) ∧
      Positive.IsRieszMeasure Ω b (fun x => ⨆ r : {r : ℝ // 0 < r},
        essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) μ ∧
      MemSobolevLoc Ω 1 le_rfl (fun x => ((fun x => ⨆ r : {r : ℝ // 0 < r},
        essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x).toReal) G'' ∧
      (∀ k : ℝ, 0 < k → ∃ v ∈ zeroTraceSubspace Ω p,
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => (min ((fun x => ⨆ r : {r : ℝ // 0 < r},
            essInf (fun x => ((u x : ℝ) : EReal))
              (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x)
              (k : EReal)).toReal)) ∧
      (fun x => ⨆ r : {r : ℝ // 0 < r}, essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => ((u x : ℝ) : EReal)) ∧
      G'' =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G := by
  have hΩv : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  have hfield := KB2_field (ν := ν) (Λ := Λ) hb hm
  have hk0 : MemLp (fun _ : Fin n → ℝ => (0 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := MemLp.zero'
  -- Step 1: the positive DMOP witness, fixed once.
  obtain ⟨⟨μd, μp, μm⟩, hd, -⟩ := DMOP.existsUnique_capSplit hn2 Ω hΩb p hp1 μ.toSignedMeasure
  obtain ⟨u, G, U, hT⟩ := DMOP.exists_isTail hn2 Ω hΩb p hp1 hpn.le b ν Λ (fun _ => 0) hb.2.1
    hν hΛ hk0 hfield _ μd μp μm hd
  obtain ⟨hnn, hμm, hprod⟩ := DMOP.nonneg_product_on_ball hn2 Ω hΩb p hp1 hpn.le c ρ hρ hball b
    ν Λ (fun _ => 0) hb.2.1 hν hΛ hk0 hfield ⟨μ, hfin⟩ μd μp μm hd hT
  obtain ⟨E, hE, hEpol, hEp⟩ := hd.2.2.2.1
  obtain ⟨hμp, hμd⟩ := KB2_split μ μd μp μm hd.1 hμm hE (hd.2.1 E hE hEpol) hEp
  have hvi : ∀ f : ↥(Problem.dirichlet.carrier Ω) → ℝ,
      ∫ᵛ x, f x ∂<•μd = ∫ x, f x ∂(μ.restrict Eᶜ) := fun f => by
    rw [hμd]
    exact VectorMeasure.integral_toSignedMeasure
  have hrep := hT.1
  set r : ℝ := (n : ℝ) + 1 with hrdef
  have hr : (n : ℝ) < r := by rw [hrdef]; linarith
  -- The product identity with `h = 1`: the flux is integrable and its divergence is `μ`.
  have hone : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ y, φ y ∂μ := by
    intro φ hφ hc hs
    obtain ⟨v, -, -, -, -⟩ := hrep.2.2.2.2 1 one_pos
    obtain ⟨z, hz0, hzv⟩ := KB2_mem_zero_comp_mul hΩv v (LipschitzWith.const (1 : ℝ))
      (B := 1) (fun _ => by simp) hφ hc hs
    obtain ⟨-, hI2, -, -, hId⟩ := hprod r hr φ (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (fun _ => 1) 1 one_pos (KB2_memSobolev_smooth _ hφ hc)
      (hφ.continuous.memLp_of_hasCompactSupport hc) hφ.continuous.continuousOn
      ⟨0, LipschitzWith.const 1⟩ (fun _ _ => rfl) (fun _ _ => rfl) ⟨z, hz0, hzv⟩
    simp only [deriv_const, zero_mul, integral_zero, zero_add, one_mul] at hId hI2
    refine ⟨hI2, ?_⟩
    rw [hId, hvi, hμp]
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
    have hφi : Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => φ y) μ :=
      (memLp_top_of_bound (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable C
        (Eventually.of_forall fun y => by simpa only [Function.comp_apply] using hC y.1)).integrable
        le_top
    exact (add_comm _ _).trans (integral_add_compl hE hφi)
  -- Step 2: the sign of the product identity with the decreasing height cutoffs.
  have hsign : ∀ k : ℝ, ∀ hk : 0 < k, ∀ (j : ℕ) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), KB2_cut k (k / ((j : ℝ) + 2)) (u x) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro k hk j φ hφ hc hs h0
    have hδ : 0 < k / ((j : ℝ) + 2) := by positivity
    have hδk : k / ((j : ℝ) + 2) ≤ 2 * k := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    obtain ⟨v, -, hvv, -, -⟩ := hrep.2.2.2.2 k hk
    obtain ⟨z, hz0, hzv⟩ := KB2_mem_zero_comp_mul hΩv v (KB2_cut_lipschitz hδ)
      (KB2_abs_cut_le k _) hφ hc hs
    have hzv' : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => KB2_cut k (k / ((j : ℝ) + 2)) (u x) * φ x := by
      filter_upwards [hzv, hvv] with x h1 h2
      rw [h1, h2, KB2_cut_trunc hk hδ hδk]
    obtain ⟨-, -, -, -, hId⟩ := hprod r hr φ (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (KB2_cut k (k / ((j : ℝ) + 2))) k hk (KB2_memSobolev_smooth _ hφ hc)
      (hφ.continuous.memLp_of_hasCompactSupport hc) hφ.continuous.continuousOn
      ⟨_, KB2_cut_lipschitz hδ⟩
      (fun t ht => by rw [KB2_cut_of_ge hδ ht, KB2_cut_of_ge hδ le_rfl])
      (fun t ht => by rw [KB2_cut_of_le hδ (by linarith), KB2_cut_of_le hδ (by linarith)])
      ⟨z, hz0, hzv'⟩
    rw [KB2_cut_of_ge hδ le_rfl, zero_mul, add_zero, hvi] at hId
    have h1 : ∫ x in (Ω : Set (Fin n → ℝ)), deriv (KB2_cut k (k / ((j : ℝ) + 2))) (u x) * φ x *
        dot (b x (G x)) (G x) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hb.2.2] with x hx
      have hd := (KB2_cut_antitone (k := k) hδ).deriv_nonpos (x := u x)
      have hdot : 0 ≤ dot (b x (G x)) (G x) :=
        le_trans (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (hx (G x)).1
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd (h0 x)) hdot
    have key : ∀ {A B C : ℝ}, A ≤ 0 → 0 ≤ C → A + B = C → 0 ≤ B := fun h1 h2 h3 => by linarith
    refine key h1 ?_ hId
    exact integral_nonneg fun x => mul_nonneg (KB2_cut_nonneg _ _ _) (h0 _)
  -- The caps of `u` are supersolutions.
  have hcap : ∀ k : ℝ, 0 < k → ∃ Gk : (Fin n → ℝ) → (Fin n → ℝ),
      Positive.IsSupersolution Ω p b
        (fun x => (min ((fun x => ((u x : ℝ) : EReal)) x) (k : EReal)).toReal) Gk := by
    intro k hk
    obtain ⟨v, -, hvv, hvg, -⟩ := hrep.2.2.2.2 k hk
    have hsup := KB2_super_cap hb hrep.1 hnn hk v hvv hvg (fun φ hφ hc hs => (hone φ hφ hc hs).1)
      (fun j φ hφ hc hs h0 => hsign k hk j φ hφ hc hs h0)
    have hfun : (fun x => (min ((fun x => ((u x : ℝ) : EReal)) x) (k : EReal)).toReal) =
        fun x => min (u x) k := funext fun x => KB2_toReal_min_coe (u x) k
    rw [hfun]
    exact ⟨_, hsup⟩
  -- Step 3: the superharmonic envelope, its gradient and its Riesz measure.
  have hb' := KB2_structureOn_mono hb (le_max_right ν Λ)
  have hνΛ : 0 < ν ∧ ν ≤ max ν Λ := ⟨hν, le_max_left _ _⟩
  have hp' : 2 < p ∧ p < (n : ℝ) := ⟨hp, hpn⟩
  have hz : AEMeasurable (fun x => ((u x : ℝ) : EReal)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    measurable_coe_real_ereal.comp_aemeasurable hrep.1
  have hzfin : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ((u x : ℝ) : EReal) ≠ ⊥ ∧ ((u x : ℝ) : EReal) ≠ ⊤ :=
    Eventually.of_forall fun x => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  obtain ⟨hwae, hsh, -⟩ := Positive.lowerRep_of_upperCaps hp' hνΛ hb' hm hz hzfin hcap
  obtain ⟨G', hG's, hG'cap, -, -⟩ := Positive.exists_weakGradient_upperCaps hp' hνΛ hb' hm hsh
  obtain ⟨μ', ⟨hfin', -, -, G'', hG''S, hflux, -⟩, -⟩ :=
    Positive.existsUnique_rieszMeasure hp' hνΛ hb' hm hsh
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [one_lt_div hn1]
    nlinarith
  have hG'1 := hG's 1 le_rfl hs1
  have hG''G' : G'' =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G' :=
    weakGradient_ae_eq (fun i => KB2_locallyIntegrableOn_comp le_rfl hG''S.2.1 i)
      (fun i => KB2_locallyIntegrableOn_comp le_rfl hG'1.2.1 i) fun i φ hφ hc hs => by
        have h1 := (hG''S.2.2 i φ hφ hc hs).2.2
        have h2 := (hG'1.2.2 i φ hφ hc hs).2.2
        exact neg_inj.1 (h1.symm.trans h2)
  -- the caps of `w` and of `u` have the same gradients, so `G' = G` a.e.
  have hcapk : ∀ j : ℕ, (fun x => if (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf (fun x => ((u x : ℝ) : EReal))
        (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x <
        (((j : ℝ) + 1 : ℝ) : EReal) then G' x else 0) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < (j : ℝ) + 1}.indicator G := by
    intro j
    have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨v, -, hvv, hvg, -⟩ := hrep.2.2.2.2 ((j : ℝ) + 1) hk
    have hc1 := hG'cap ((j : ℝ) + 1)
    have hvS := KB2_memSobolev_of v
    have hfe : (fun x => (min ((fun x => ⨆ r : {r : ℝ // 0 < r},
        essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x)
          (((j : ℝ) + 1 : ℝ) : EReal)).toReal) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        ⇑v.value := by
      filter_upwards [hwae, hvv, hnn] with x h1 h2 h3
      rw [h1, h2, KB2_toReal_min_coe]
      unfold trunc
      exact (max_eq_right (le_min (by linarith) (by linarith))).symm
    refine (weakGradient_ae_eq (fun i => KB2_locallyIntegrableOn_comp _ hc1.2.1 i)
      (fun i => KB2_locallyIntegrableOn_comp (r := p) Fact.out
        (KB2_memLpLoc_of_memLp Fact.out hvS.2.1) i) fun i φ hφ hc hs => ?_).trans ?_
    · have h1 := (hc1.2.2 i φ hφ hc hs).2.2
      have h2 := (hvS.2.2 i φ hφ hc hs).2.2
      have h1' : ∫ x in (Ω : Set (Fin n → ℝ)), v.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), (fun x => if (fun x => ⨆ r : {r : ℝ // 0 < r},
            essInf (fun x => ((u x : ℝ) : EReal))
              (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) x <
              (((j : ℝ) + 1 : ℝ) : EReal) then G' x else 0) x i * φ x := by
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [hfe] with x hx
        rw [hx]
      exact neg_inj.1 (h1'.symm.trans h2)
    · filter_upwards [hvg] with x hx
      rw [← hx]
  have hG'G : G' =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G := by
    filter_upwards [ae_all_iff.2 hcapk, hwae] with x h1 h2
    obtain ⟨j, hj⟩ := exists_nat_gt |u x|
    have hlt : |u x| < (j : ℝ) + 1 := by linarith
    have h3 := h1 j
    split_ifs at h3 with hc
    · rwa [Set.indicator_of_mem (show x ∈ {x | |u x| < (j : ℝ) + 1} from hlt)] at h3
    · have hc' : (⨆ r : {r : ℝ // 0 < r}, essInf (fun x => ((u x : ℝ) : EReal))
          (volume.restrict ((Ω : Set (Fin n → ℝ)) ∩ euclidBall x r.val))) <
          (((j : ℝ) + 1 : ℝ) : EReal) := by
        rw [h2]
        exact EReal.coe_lt_coe_iff.2 ((le_abs_self _).trans_lt hlt)
      exact absurd hc' hc
  have hG''G := hG''G'.trans hG'G
  have hlf : IsLocallyFiniteMeasure μ := inferInstance
  refine ⟨μd, μp, μm, u, G, U, G'', hd, hT, hsh, fun x hx => ?_,
    ⟨hfin', hreg, hlf, G'', hG''S, hflux, fun φ hφ hc hs => ?_⟩, hG''S, fun k hk => ?_, hwae,
    hG''G⟩
  · refine le_iSup_of_le (⟨1, one_pos⟩ : {r : ℝ // 0 < r}) ?_
    refine le_essInf_of_ae_le 0 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hnn] with y hy
    exact EReal.coe_nonneg.2 hy
  · refine (integral_congr_ae ?_).trans (hone φ hφ hc hs).2
    filter_upwards [hG''G] with x hx
    rw [hx]
  · obtain ⟨v, hv0, hvv, -, -⟩ := hrep.2.2.2.2 k hk
    refine ⟨v, hv0, ?_⟩
    filter_upwards [hvv, hwae, hnn] with x h1 h2 h3
    rw [h1, h2, KB2_toReal_min_coe]
    unfold trunc
    exact max_eq_right (le_min (by linarith) (by linarith))

/-- On a ball `B = B(c, ρ)`: for
`2 < p < n`, a structural strictly monotone field `b` on `B` and a finite regular positive measure
`μ` on `B`, some nonnegative superharmonic `w` on `B` has Riesz measure `μ`, a weak gradient `G`
in `W^{1,1}_loc(B)`, and all positive caps in `W^{1,p}_0(B)`. -/
theorem KB2_superharmonic_witness (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ) (c : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure (euclidBall c ρ))
    (hb : Positive.StructureOn (euclidBall c ρ) p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (euclidBall c ρ : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hreg : μ.Regular) (hfin : IsFiniteMeasure μ) :
    ∃ (w : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      Positive.IsSuperharmonic (euclidBall c ρ) p b w ∧
      (∀ x ∈ (euclidBall c ρ : Set (Fin n → ℝ)), 0 ≤ w x) ∧
      Positive.IsRieszMeasure (euclidBall c ρ) b w μ ∧
      MemSobolevLoc (euclidBall c ρ) 1 le_rfl (fun x => (w x).toReal) G ∧
      (∀ k : ℝ, 0 < k → ∃ v ∈ zeroTraceSubspace (euclidBall c ρ) p,
        v.value =ᵐ[volume.restrict (euclidBall c ρ : Set (Fin n → ℝ))]
          (fun x => (min (w x) (k : EReal)).toReal)) := by
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  obtain ⟨_, _, _, _, _, _, G'', -, -, hsh, hnn, hR, hS, hcap, -, -⟩ :=
    KB2_witness_data p ν Λ hp hpn hν hΛ (euclidBall c ρ) c ρ hρ rfl b μ hb hm hreg hfin hn2
      (KB2_isBounded_ball rfl) (by linarith)
  exact ⟨_, G'', hsh, hnn, hR, hS, hcap⟩

/-! ### The lower bound -/

/-- The Wolff potential vanishes when the measure does not charge the ball. -/
theorem KB2_wolff_eq_zero {p : ℝ} (hp : 1 < p) {m : Measure (Fin n → ℝ)} {x : Fin n → ℝ}
    {r : ℝ} (h : m {y | len (y - x) < r} = 0) : wolff p hp m x r = 0 := by
  unfold wolff
  refine (setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun t ht => ?_).trans
    lintegral_zero
  have h0 : m {y | len (y - x) < t} = 0 :=
    measure_mono_null (fun y (hy : len (y - x) < t) => show len (y - x) < r from hy.trans ht.2) h
  simp only
  rw [h0, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (one_div_pos.2 (by linarith)),
    ENNReal.zero_div]

/-- Away from `B(x₀, 2R)` the truncated potential of a measure carried by `B(x₀, R)` vanishes. -/
theorem KB2_wolff_far {p : ℝ} (hp : 1 < p) {x₀ : Fin n → ℝ} {R ρ : ℝ}
    {μ : Measure (euclidBall x₀ ρ)}
    (hsupp : μ.support ⊆ {y : euclidBall x₀ ρ | (y : Fin n → ℝ) ∈ euclidBall x₀ R})
    {x : Fin n → ℝ} {r s : ℝ} (hrs : r + R ≤ s) (hx : s ≤ len (x - x₀)) :
    wolff p hp (μ.map Subtype.val) x r = 0 := by
  refine KB2_wolff_eq_zero hp ?_
  rw [Measure.map_apply measurable_subtype_coe
    (show MeasurableSet {y : Fin n → ℝ | len (y - x) < r} from
      (euclidBall x r).isOpen.measurableSet)]
  refine measure_mono_null (t := (μ.support)ᶜ)
    (fun y hy => show y ∉ μ.support from fun hys => ?_) (Measure.measure_compl_support (μ := μ))
  have h1 : len ((y : Fin n → ℝ) - x₀) < R := hsupp hys
  have h2 : len ((y : Fin n → ℝ) - x) < r := hy
  have h3 := PLaplace.len_sub_le x (y : Fin n → ℝ) x₀
  have h4 := PLaplace.len_sub_comm x (y : Fin n → ℝ)
  linarith

/-- The lower bound `W^μ(x, r)/C ≤ w(x)` on `B(x₀, 4R)`: from the interior Wolff lower bound in
`B(x₀, 2R)`, and trivially
outside, where the truncated potential vanishes. -/
theorem KB2_lower (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (C₁ C : ℝ) (hC₁ : 0 ≤ C₁)
    (hC : C₁ ≤ C)
    (hWI : ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → {y | len (y - x) ≤ 2 * R} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (wolff p (by linarith) (μ.map Subtype.val) x R : EReal) ≤ (C₁ : EReal) * u x)
    (x₀ : Fin n → ℝ) (R : ℝ) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (euclidBall x₀ (4 * R))) (hb : Positive.StructureOn (euclidBall x₀ (4 * R)) p ν
        Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hsupp : μ.support ⊆ {y : euclidBall x₀ (4 * R) | (y : Fin n → ℝ) ∈ euclidBall x₀ R})
    (w : (Fin n → ℝ) → EReal) (hsh : Positive.IsSuperharmonic (euclidBall x₀ (4 * R)) p b w)
    (hri : Positive.IsRieszMeasure (euclidBall x₀ (4 * R)) b w μ)
    (hnn : ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), 0 ≤ w x) (r : ℝ) (hr : 0 < r)
    (hrR : r < R) :
    ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
      ((wolff p (by linarith) (μ.map Subtype.val) x r / ENNReal.ofReal C : ENNReal) : EReal) ≤
        w x := by
  intro x hx
  by_cases hx2 : len (x - x₀) < 2 * R
  · have hsub : {y | len (y - x) ≤ 2 * r} ⊆ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) :=
      fun y (hy : len (y - x) ≤ 2 * r) => by
        change len (y - x₀) < 4 * R
        have := PLaplace.len_sub_le y x x₀
        linarith
    have hnn' : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ w y :=
      fun y hy => hnn y (hsub (le_of_lt (show len (y - x) < 2 * r from hy)))
    have key := hWI _ b hb hm x r hr hsub w μ hsh hri hnn'
    by_cases hwt : w x = ⊤
    · rw [hwt]
      exact le_top
    have hw0 := hnn x hx
    have hwb : w x ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hw0
    set a := (w x).toReal with ha
    have ha0 : 0 ≤ a := EReal.toReal_nonneg hw0
    have hwr : w x = ((ENNReal.ofReal a : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ha0, ha, EReal.coe_toReal hwt hwb]
    rw [hwr] at key ⊢
    rw [show (C₁ : EReal) = ((ENNReal.ofReal C₁ : ENNReal) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC₁], ← EReal.coe_ennreal_mul,
      EReal.coe_ennreal_le_coe_ennreal_iff] at key
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    refine ENNReal.div_le_of_le_mul (key.trans ?_)
    rw [mul_comm]
    gcongr
  · rw [KB2_wolff_far (by linarith) hsupp (s := 2 * R) (by linarith) (not_lt.1 hx2),
      ENNReal.zero_div]
    simpa using hnn x hx

end PLaplace.Testing
