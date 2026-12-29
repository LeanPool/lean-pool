/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.Limit.HodgeTateProjectors

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Limits of crystalline representations with bounded weights are crystalline. The hypothesis here
is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is Liu's
theorem for the image of the group ring. Limit formulas for weight multiplicities and killing
polynomials are also proved. Source: T. Liu, Torsion p-adic Galois representations and a conjecture
of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de représentations cristallines,
Compositio Math. 140 (2004) 1473–1498; for the passage from traces to the image of the group ring P.
Wake, C. Wang-Erickson, Deformation conditions for pseudorepresentations, Forum Math. Sigma 7
(2019).

This file: Uniform limits of traces keep crystallinity, Hodge-Tate weights and killing
polynomials. -/

@[expose] public section

namespace GRH

attribute [-simp] map_eq_zero isUnit_map_iff
open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set
  hodgeTateMaps TensorProduct Function LinearMap Amax Filter

private lemma periodTensorMap_baseChange {ℓ} [ThePrime ℓ] {T T' : Type}
    [AddCommGroup T] [Module ℤ_[ℓ] T] [AddCommGroup T'] [Module ℤ_[ℓ] T']
    (f : T →ₗ[ℤ_[ℓ]] T') (x : Amax ⊗[ℤ_[ℓ]] T) :
    f.baseChange Bcris (periodTensorMap Amax Bcris id x) = periodTensorMap Amax Bcris f x := by
  exact TensorProduct.inductionOn x (fun _ _ ↦ rfl)
    (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])

private lemma periodTensorMap_eval₂_sum {ℓ} [ThePrime ℓ] {m T : Type}
    [Ring T] [Algebra ℤ_[ℓ] T] (f : T →ₗ[ℤ_[ℓ]] (m → PadicAlgCl ℓ))
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (δ : Amax)
    (D : End Bcris (Bcris ⊗[ℤ_[ℓ]] (m → PadicAlgCl ℓ))) {n e : ℕ}
    {Q : (PadicAlgCl ℓ)[X]} (hQ : natDegree Q < n)
    (hY : ∀ j, periodTensorMap Amax Bcris f (Y j) =
      (((ℓ : Bcris) ^ e • D) ^ j) ((ℓ ^ e) ^ (n - j) •
        periodTensorMap Amax Bcris f (δ ⊗ₜ[ℤ_[ℓ]] 1))) :
    periodTensorMap Amax Bcris id (∑ j ∈ range n, lTensor Amax (Q.coeff j • f) (Y j)) =
      (δ • ((ℓ : Bcris) ^ e) ^ n) • Q.eval₂ (coefEnd (PadicAlgCl ℓ) _) D (1 ⊗ₜ[ℤ_[ℓ]] f 1) := by
  choose G hG using (Y · |>.exists_finset)
  have sum_values := Finset.sum_congr (s₁ := range n) rfl fun j _ ↦
    congrArg (coefEnd (PadicAlgCl ℓ) (m → PadicAlgCl ℓ) (Q.coeff j) ·) (hY j)
  simpa +contextual [eval₂_eq_sum_range' _ hQ, smul_sum, periodTensorMap, hG, smul_comm _ δ,
    tmul_eq_smul_one_tmul δ, ← Nat.cast_smul_eq_nsmul Bcris, smul_smul, ← pow_add, mem_range_le,
    _root_.smul_pow] using sum_values

private def WeightedTraceLimit {ℓ} [ThePrime ℓ] {G m I : Type} [Group G] [Fintype m]
    (r : G →* GL m (PadicAlgCl ℓ)) {ι : I → Type} [∀ η, Fintype (ι η)] (F : Filter I)
    (a : ∀ η, ι η → PadicAlgCl ℓ) (ρ : ∀ η, ι η → PadicRep G ℓ)
    (b : PadicAlgCl ℓ) (c : ∀ η, ι η → PadicAlgCl ℓ) : Prop :=
  TendstoUniformly (fun η g ↦ ∑ x, (a * c) η x * ((ρ η x).rep g).val.trace)
    ((b * ·.val.trace) ∘ r) F

private lemma weightedTraceLimit_groupRing {ℓ} [ThePrime ℓ] {G m I : Type} [Group G] [Fintype m]
    {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type} [∀ η, Fintype (ι η)]
    {F : Filter I} {a : ∀ η, ι η → PadicAlgCl ℓ} {ρ : ∀ η, ι η → PadicRep G ℓ}
    {b c} (H : WeightedTraceLimit r F a ρ b c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in F, ∀ y : ℤ_[ℓ][G],
      b * (groupRingHom ⟨r⟩ y).trace -
        ∑ x, (a * c) η x * (groupRingHom (ρ η x) y).trace ∈ ball 0 ε := by
  exact (tendstoUniformly_iff.1 H ε hε).mono fun n h y ↦ by
    simpa [lift_apply, Finsupp.sum, mul_sum, univ.sum_comm, smul_sub, smul_sum, -mem_ball] using!
      sum_mem (S := ball_openAddSubgroup _ hε) fun g _ ↦ balanced_ball_zero.smul_mem
        (y.coeff g).property (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 (h g)))

private lemma weightedTraceLimit_relation {ℓ} [ThePrime ℓ] {G m I : Type} [Group G] [Fintype m]
    {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type} [∀ η, Fintype (ι η)]
    {F : Filter I} [NeBot F] {a : ∀ η, ι η → PadicAlgCl ℓ} {ρ : ∀ η, ι η → PadicRep G ℓ}
    (hn : IsTraceNondeg r) (S : Finset ℕ) {b : ℕ → PadicAlgCl ℓ}
    {c : ℕ → (η : I) → ι η → PadicAlgCl ℓ}
    (H : ∀ {l}, WeightedTraceLimit r F a ρ (b l) (c l)) (y : I → ℕ → ℤ_[ℓ][G])
    (h : ∀ θ x, ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (e : ∀ θ, M = ∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l)) : M = 0 := by
  obtain ⟨t₀⟩ := F.nonempty_of_neBot
  refine hn _ (by simp (maxDischargeDepth := 9) [e t₀, lift_apply, Finsupp.sum, sum_mem,
    smul_of_tower_mem, mem_span_of_mem]) fun g ↦ ?_
  have limit := tendsto_finsetSum S fun l _ ↦ tendsto_nhds.2
    (fun ε hε ↦ (weightedTraceLimit_groupRing (@H l) hε).mono fun θ ht ↦ ht (y θ l * .single g 1))
  exact (tendsto_const_nhds_iff.1 (limit.congr fun θ ↦
    by simpa [e θ, sum_mul, mul_sum, mul_assoc, S.sum_comm] using
      congr(∑ x, _ * ($(h θ x) * ((ρ θ x).rep g).val).trace))).trans sum_const_zero

/-- Let tr r (r continuous, with `IsTraceNondeg`) be a uniform limit of combinations of traces of
continuous representations unramified or crystalline at A, finitely many in all or all with jumps J.
So is r; jump multiplicities and, under coefficientwise uniform convergence, killing polynomials of
bounded degree pass to r.

Known result: Limits of crystalline representations with bounded weights are crystalline. -/
lemma local_clauses_of_trace_limit {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m I : Type} [Field E]
  [EmbeddedNumberField E] [Fintype m] {r : GalRep ℓ E m} {A} (hr : Continuous r) (hn : IsTraceNondeg
  r) R {R' J} {ι : I → Type} [∀ η, Fintype (ι η)] F [NeBot F] (a J' : ∀ _ _, _) (ρ : ∀ η, ι η →
  PadicRep _ ℓ) (hc : ∀ η i, Continuous (ρ η i).rep) (hU : ∀ η i, IsGoodAt (ρ η i).rep A) (hJ :
  ∀ η i, JumpsRelAt (ρ η i).rep A R' (J' η i)) (hS : Finite I ∨ ∀ η i, HasJumpsAt (ρ η i).rep A J)
  (T : TendstoUniformly (fun η g ↦ ∑ i, a η i * ((ρ η i).rep g).val.trace) (r · |>.val.trace) F)
      (h' :
  ∀ τ u (x : ∀ _ _, ℕ) (n : ℕ), (∀ η i, R' ((J' η i τ).count u) (x η i)) → F.Tendsto (fun η ↦ ∑ i,
  a η i * x η i) (nhds n) → R ((J τ).count u) n) : IsGoodAt r A ∧ JumpsRelAt r A R J ∧
  ∀ ⦃s N P⦄ ⦃Q : ∀ _ _, _⦄, natDegree P < N → (∀ η i, natDegree (Q η i) < N ∧ PolyKillsAt
  (ρ η i).rep A s (Q η i)) → (∀ l, TendstoUniformly (fun η g ↦ ∑ i, a η i * (Q η i).coeff l *
  ((ρ η i).rep g).val.trace) (fun g ↦ P.coeff l * (r g).val.trace) F) → PolyKillsAt r A s P := by
  classical
  let W b c := TendstoUniformly (fun η g ↦ ∑ x, (a * c) η x * ((ρ η x).rep g).val.trace)
    ((b * ·.val.trace) ∘ r) F
  obtain ⟨⟨t₀⟩, T : W 1 1⟩ := F.nonempty_of_neBot, by simpa [W]
  have B {b c} (H : W b c) η hη := weightedTraceLimit_groupRing H (ε := η) hη
  have Z S {b c : ℕ → _} (H : ∀ {l}, W (b l) (c l)) (y : ∀ _ _, _)
      (h : ∀ θ x, ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) _ = 0)
      {M} (e : ∀ θ, M = ∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l)) : M = 0 :=
    weightedTraceLimit_relation hn S @H y h e
  obtain ⟨p, g, hg⟩ := @PadicInt.maximalIdeal_eq_span_p ℓ, Classical.skolem.1 exists_gp_eq_algHom
  let Δ := decompGroup Gal(Ω/E) A
  let X η := Option.elim' ⟨r⟩ (ρ η)
  have atPlace [embedding : PadicPlaceEmbedding E A ℓ] :
      IsCrystalline (decompRep r A) ∧
      (∀ (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (g : Gp ℓ), (∀ x, γ x = ↑(g x)) →
        ∀ w, R ((J (.comp ιℓ.symm
          (.comp ↑g⁻¹ (embedding.e.comp (algebraMap ..)) : E →+* PadicAlgCl ℓ))).count w)
          (jump (decompRep r A) γ w)) ∧
      ∀ (s : Gal(Ω/E)) (n : ℕ) (P : (PadicAlgCl ℓ)[X])
        (Q : ∀ θ, ι θ → (PadicAlgCl ℓ)[X]), natDegree P < n →
        (∀ θ i, natDegree (Q θ i) < n ∧ PolyKillsAt (ρ θ i).rep A s (Q θ i)) →
        (∀ j, TendstoUniformly
          (fun θ g ↦ ∑ i, a θ i * (Q θ i).coeff j * ((ρ θ i).rep g).val.trace)
          (fun g ↦ P.coeff j * (r g).val.trace) F) →
        ∀ (m : s ∈ Δ) (k : ℕ), IsWeilPair (embedding.toGp ⟨s, m⟩) k →
          IsKilledBy (decompRep r A) ⟨s, m⟩ k P := by
    choose L q u _ _ hs hu _ U using fun η ↦ exists_finite_groupRing_quotient Δ (τ :=
      X η) (·.rec hr (hc η))
    have b η : ∀ᶠ k in cofinite, ∀ o γ, jump (decompRep (X η o).rep A) γ k = 0 := exists_jump_bound
      (ρ := actionRep _ (L η) (.domRestrict ((lift _ _ _).symm (q η)) _)).rec fun _ h ↦ (finite_Icc
      ..).subset (h · ∘ mt fun e o γ ↦ jump_eq_zero_iff.2 fun f a ↦ f.ext fun v ↦ (congrArg f (by
      simp [asSemilinear])).trans congr($(jump_eq_zero_iff.1 e _
      (pull (asSemilinear (applyVec (u _ o)) (v, γ)) (by simp [hu, asSemilinear]) ⟨_,
          a⟩).property) 1))
    have ⟨d, hd⟩ := ((hS.elim (fun _ ↦ .all b) fun H ↦ ((b t₀).and (∑ τ, J
      τ).finite_toSet.compl_mem_cofinite).mono fun k h η ↦ (·.rec (h.1 none) fun x γ ↦ by
      simp at h; erw [← H η x (hg γ)]; simp [*])).image Int.natAbs).bddAbove
    let α := singleHom.comp (((Units.coeHom _).comp (χ⁻¹ ^ d)).prod Δ.subtype)
    have ew {σ} g x : viaGroupRing α σ g x =
      (χ g ^ (-d : ℤ)).val • decompRep σ.rep A g x := by simp [α]
    have K η o c : IsCrystalline .. ∧ IsCrystallineUpTo (2 * d) (viaGroupRing α (X η o)) := ⟨c,
      c.tate_twist _ ew, fun γ u h ↦ by have := hd ⟨u -
      d, by simp [← jump_twist_cyclotomicGp _ ew]; tauto, rfl⟩; omega⟩
    choose C H using fun θ o ↦ K θ o (o.rec (.tate_twist (isCrystalline_of_trace_limit α hr hn (X :=
      ρ) (K · · (hU ..).2 |>.2) hc (B T · · |>.exists.imp fun _ b y z ↦
      le_of_lt (by simpa [z] using! b y))) d (by simp [α, smul_smul, ← mul_pow])) (hU θ · |>.2))
    refine ⟨C t₀ none, ?_, ?_⟩
    · intro γ g compatibility w
      refine h' _ w _ _ (hJ · · compatibility w) ?_
      have N {x} : ‖γ x‖ = ‖x‖ := by simp [*, ← smul_coe_Cp]
      choose t z hz S using (exists_uniform_trace_sum_eq_jump _ _ (w - -d)).imp fun t S θ ↦
        S (finBasis ..) 1 (U θ (H θ))
      choose y hy using (hs · <| finBasis ℤ_[ℓ] _ ·)
      refine tendsto_nhds.2 fun ε e ↦ (exists_pos_mul_lt e ‖t‖).elim fun δ ⟨e, k⟩ ↦ (B T δ
        e).mono fun θ
        h ↦ k.trans_le' (.trans_eq' (norm_mul_le_of_le le_rfl
          (norm_tsum_le_of_forall_le_of_nonneg e.le
        fun s ↦ (norm_mul_le_of_le (hz θ s) N.le).trans (by simpa using (h (y θ s)).le))) ?_)
      have S o := S θ γ ⟨.toHomUnits _⟩ (u θ o) (by simp [hu]) (by simp) (H θ o).1.isPotCrys
      simpa [← hy, hu, mul_sub, mul_sum, sum_comm (γ := ι _), mul_left_comm (γ _),
        dist_eq_norm', ← N,
        ↓jump_twist_cyclotomicGp _ ew] using! congr(‖$(S none) - ∑ x, γ (a θ x) * $(S x)‖)
    · intro s n P Q hP h O m k w
      -- the powers of a Weil element have bounded denominators; linear forms on `Amax` read them
      obtain ⟨⟨δ, D, S⟩, ⟨c⟩⟩ := Lift.uniform_period_bound Δ _, p ▸ nonempty_adicBasis _ p
      choose Y V using fun θ N ↦ span_le (p := (periodTensorMap _ _ id).range.comap
        (.restrictScalars _
        _ ∘ₗ periodTensorMap _ _ id)).2 (fun y a ↦ ⟨_,
        .symm ((linearFrob_apply (U θ (H θ)).1.isPotCrys (w.pow N) (fixedPeriods.map (by simp)
        ((nearOne _).univ_mem' a))).trans (tensorAction_periodTensorMap (fun _ ↦ id_apply _) ..))⟩)
        (nsmul_mem ((S (finBasis ..) (U θ (H θ))).1 1) ((ℓ ^ (k * d)) ^ (n - N)))
      choose G hG using (Y · · |>.exists_finset)
      have periodTensorCoefficients (θ) (o) (v) (Q : (PadicAlgCl ℓ)[X]) (h : natDegree Q < n) :
          ∃ M, periodTensorMap _ _ id M = (δ • (ℓ ^ (k * d) : Bcris) ^ n) •
            Q.eval₂ (coefEnd (PadicAlgCl ℓ) _) (linearFrob (decompRep (X θ o).rep A) ⟨s, m⟩ k)
              (1 ⊗ₜ[ℤ_[ℓ]] v) ∧
          ∀ f, lift (lsmul .. ∘ₗ f) M = (∑ N ∈ range n, Q.coeff N • groupRingHom _
            (surjInv (hs θ) (lift (lsmul .. ∘ₗ f) (Y θ N)))) *ᵥ v := by
        refine ⟨∑ N ∈ range n, lTensor _ (Q.coeff N • applyVec (u θ o) v) (Y θ N), ?_, ?_⟩
        · let D := linearFrob (decompRep (X θ o).rep A) ⟨s, m⟩ k
          have power N : linearFrob (viaGroupRing α (X θ o)) (⟨s, m⟩ ^ N) (N * k) =
              (((ℓ : Bcris) ^ (k * d) • D) ^ N) := by
            rw [linearFrob_pow (H θ o).1.isPotCrys w,
              linearFrob_twist_cyclotomicGp (C θ o).isPotCrys w d ew]
          have values N := (congrArg _ (V θ N)).trans (baseChange_linearFrob
            (U θ (H θ)).1.isPotCrys (w.pow N) (H θ o).1.isPotCrys (applyVec (u θ o) v)
            (by simp [hu]) _)
          let f : L θ →ₗ[ℤ_[ℓ]] ((X θ o).Index → PadicAlgCl ℓ) := applyVec (u θ o) v
          have f_one : f 1 = v := by simp [f, applyVec]
          simpa only [f_one] using
            periodTensorMap_eval₂_sum f (Y θ) δ D (e := k * d) h (fun N ↦ by
              have value := values N
              change f.baseChange Bcris (periodTensorMap Amax Bcris id (Y θ N)) = _ at value
              simp only [periodTensorMap_baseChange, power N, map_nsmul] at value
              rw [map_nsmul]
              exact value)
        · simp [← hu, hG, surjInv_eq, sum_mulVec, smul_sum, smul_comm (Q.coeff _)]
      choose M V E using fun θ o {Q} (h : natDegree Q < n) v ↦ periodTensorCoefficients θ o v Q h
      have Z f := Z _ @O _ (fun θ x ↦ ext_iff_mulVec.2 fun v ↦ by
        erw [← E θ x (h ..).1,
          periodTensorMap_injective (a₂ := 0) ((V ..).trans (((h ..).2.2 w).2 ▸ smul_zero _))]
        simp; rfl) fun θ ↦ ext_iff_mulVec.2 fun v ↦ (E t₀ none hP v f).symm.trans
        (periodTensorMap_injective (V t₀ none hP v ▸ V θ none hP v) ▸ E ..)
      use (C t₀ none).isPotCrys, (isBaseChange ..).algHom_ext _ _ fun v ↦ ?_
      simpa [D.ne_zero, Algebra.smul_def δ, (NeZero.of_faithfulSMul ℚ_[ℓ] _ ℓ).out,
        tensor_eq_zero_of_separating c.eq_zero_of_coord _
        fun f ↦ (E ..).trans (Z _ ▸ zero_mulVec v)] using! (V t₀ none hP v).symm
  refine ⟨⟨?_, @fun l ↦ (@atPlace l).1⟩, fun l γ g b w ↦ (@atPlace l).2.1 γ g b w, ?_⟩
  · intro l s b
    simpa using Z {0} T (fun _ _ ↦ .single s 1 - 1) (by simp [(hU ..).1, *]) fun _ ↦ rfl
  · intro s n P Q hP h O
    refine ⟨?_, @fun l m k w ↦ (@atPlace l).2.2 s n P Q hP h O m k w⟩
    exact fun l ↦ Z (range n) @O (fun _ ↦ (.single s 1 ^ ·))
      (by simp [(h ..).2.1, *, ← aeval_eq_sum_range']) (by simp [aeval_eq_sum_range' hP])

end GRH
