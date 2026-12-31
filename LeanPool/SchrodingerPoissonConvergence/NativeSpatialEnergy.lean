/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.SpatialEnergy

/-! # Homogeneous spatial control by the native directed C19 energy -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Filter Topology LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

private def boxSite (o : CubicSite) (x y z : ℕ) : CubicSite :=
  fun j => o j + ![(x : ℤ), (y : ℤ), (z : ℤ)] j

private theorem boxSite_faces (o : CubicSite) (x y z : ℕ) :
    infiniteC19.neighbor (boxSite o x y z) 0 = boxSite o (x + 1) y z ∧
    infiniteC19.neighbor (boxSite o x y z) 2 = boxSite o x (y + 1) z ∧
    infiniteC19.neighbor (boxSite o x y z) 4 = boxSite o x y (z + 1) := by
  change infiniteC19Neighbor (boxSite o x y z) 0 = boxSite o (x + 1) y z ∧
    infiniteC19Neighbor (boxSite o x y z) 2 = boxSite o x (y + 1) z ∧
    infiniteC19Neighbor (boxSite o x y z) 4 = boxSite o x y (z + 1)
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    norm_num [boxSite, infiniteC19Neighbor, c19Coord] <;> omega

theorem bondPair_self (p : Profile CubicSite) (i : CubicSite) :
    bondPair infiniteC19 p p i =
      ∑ d : C19Neighbor, c19Weight d * ‖edgeDifference infiniteC19 p i d‖ ^ 2 := by
  have he (a : ℂ) : realPair a a = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [realPair, Complex.mul_re, Complex.normSq_apply]
  simp only [bondPair, he]

theorem native_bond_energy_nonneg (p : Profile CubicSite) (i : CubicSite) :
    0 ≤ bondPair infiniteC19 p p i := by
  rw [bondPair_self]
  exact sum_nonneg fun d _ => mul_nonneg (c19_weight_positive d).le (sq_nonneg _)

private theorem three_faces_le (p : Profile CubicSite) (o : CubicSite) (x y z : ℕ) :
    let i := boxSite o x y z
    2 * (‖p (boxSite o (x + 1) y z) - p i‖ ^ 2 + ‖p (boxSite o x (y + 1) z) - p i‖ ^ 2 +
      ‖p (boxSite o x y (z + 1)) - p i‖ ^ 2) ≤ bondPair infiniteC19 p p i := by
  let i := boxSite o x y z
  let f d := c19Weight d * ‖edgeDifference infiniteC19 p i d‖ ^ 2
  have hf : (∑ d ∈ ({0, 2, 4} : Finset C19Neighbor), f d) ≤ ∑ d : C19Neighbor, f d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ =>
      mul_nonneg (c19_weight_positive d).le (sq_nonneg _)
  have h02 : (0 : C19Neighbor) ∉ ({2, 4} : Finset C19Neighbor) := by decide
  have h24 : (2 : C19Neighbor) ∉ ({4} : Finset C19Neighbor) := by decide
  rw [sum_insert h02, sum_insert h24, sum_singleton] at hf
  obtain ⟨hx, hy, hz⟩ := boxSite_faces o x y z
  change 2 * (_ + _ + _) ≤ bondPair infiniteC19 p p i
  rw [bondPair_self]
  simp only [f, edgeDifference, i, hx, hy, hz] at hf
  have hweights : c19Weight 0 = 2 ∧ c19Weight 2 = 2 ∧ c19Weight 4 = 2 := by
    norm_num [c19Weight]
  rw [hweights.1, hweights.2.1, hweights.2.2] at hf
  simp only [edgeDifference, i]
  linarith only [hf]

/-- Three positive face directions already provide the Sobolev control.
    The bounding energy contains all eighteen native directed C19 weights. -/
private theorem transformed_box_sobolev (n : ℕ) (o : CubicSite) (p : Profile CubicSite)
    (f : CubicSite → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hLip : ∀ i j, |f i - f j| ≤ ‖p i - p j‖)
    (hx : ∀ y z, f (boxSite o n y z) = 0) (hy : ∀ x z, f (boxSite o x n z) = 0)
    (hz : ∀ x y, f (boxSite o x y n) = 0) :
    boxSum n (fun x y z => f (boxSite o x y z) ^ 6) ≤
      512 * (boxSum n (fun x y z => bondPair infiniteC19 p p (boxSite o x y z))) ^ 3 := by
  let F := fun x y z => f (boxSite o x y z)
  let E := boxSum n (fun x y z => bondPair infiniteC19 p p (boxSite o x y z))
  have hsq (i j : CubicSite) : (f i - f j) ^ 2 ≤ ‖p i - p j‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hLip i j) 2
  have hfaces : 2 * faceGradientSq n F ≤ E := by
    have hb := boxSum_le n (f := fun x y z => 2 *
      ((F (x + 1) y z - F x y z) ^ 2 + (F x (y + 1) z - F x y z) ^ 2 +
        (F x y (z + 1) - F x y z) ^ 2)) fun x _ y _ z _ =>
          (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (hsq _ _) (hsq _ _)) (hsq _ _)) (by norm_num)).trans
              (three_faces_le p o x y z)
    simpa only [E, faceGradientSq, boxSum, ← mul_sum, sum_add_distrib] using hb
  have hG : 0 ≤ faceGradientSq n F := by
    unfold faceGradientSq boxSum
    positivity
  have hpow := pow_le_pow_left₀ hG (show faceGradientSq n F ≤ E / 2 by linarith only [hfaces]) 3
  change boxSum n (fun x y z => F x y z ^ 6) ≤ 512 * E ^ 3
  exact (box_sobolev_sixth n F (fun _ _ _ => hf _) hx hy hz).trans (by
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (4096 : ℝ) by norm_num)
    calc
      _ ≤ 4096 * (E / 2) ^ 3 := h
      _ = _ := by ring)

private def boxEmbedding (o : CubicSite) : (ℕ × (ℕ × ℕ)) ↪ CubicSite where
  toFun i := boxSite o i.1 i.2.1 i.2.2
  inj' := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    have hx := congrFun h (0 : Fin 3)
    have hy := congrFun h (1 : Fin 3)
    have hz := congrFun h (2 : Fin 3)
    simp [boxSite] at hx hy hz
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem boxEmbedding_apply (o : CubicSite) (i : ℕ × (ℕ × ℕ)) :
    boxEmbedding o i = boxSite o i.1 i.2.1 i.2.2 := rfl

private theorem exists_box (s : Finset CubicSite) :
    ∃ (o : CubicSite) (n : ℕ), s ⊆ (range n ×ˢ (range n ×ˢ range n)).map (boxEmbedding o) := by
  let R := s.sup fun i => (i 0).natAbs + (i 1).natAbs + (i 2).natAbs
  let o : CubicSite := fun _ => -(R : ℤ)
  refine ⟨o, 2 * R + 1, ?_⟩
  intro i hi
  have hR : (i 0).natAbs + (i 1).natAbs + (i 2).natAbs ≤ R :=
    le_sup (f := fun j => (j 0).natAbs + (j 1).natAbs + (j 2).natAbs) hi
  have hcoord (j : Fin 3) : (i j).natAbs ≤ R := by
    fin_cases j
    · change (i 0).natAbs ≤ R
      omega
    · change (i 1).natAbs ≤ R
      omega
    · change (i 2).natAbs ≤ R
      omega
  let u (j : Fin 3) := (i j + (R : ℤ)).toNat
  have hu (j : Fin 3) : (u j : ℤ) = i j + (R : ℤ) := by
    have h₁ : -i j ≤ ((-i j).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h₁
    have h₂ := hcoord j
    exact Int.toNat_of_nonneg (by omega)
  have hlt (j : Fin 3) : u j < 2 * R + 1 := by
    have h₁ : i j ≤ ((i j).natAbs : ℤ) := Int.le_natAbs
    have h₂ := hcoord j
    have h₃ := hu j
    omega
  refine mem_map.mpr ⟨(u 0, u 1, u 2), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (hlt 0),
      mem_product.mpr ⟨mem_range.mpr (hlt 1), mem_range.mpr (hlt 2)⟩⟩
  · rw [boxEmbedding_apply]
    funext j
    fin_cases j
    · change -(R : ℤ) + (u 0 : ℤ) = i 0
      rw [hu 0]
      ring
    · change -(R : ℤ) + (u 1 : ℤ) = i 1
      rw [hu 1]
      ring
    · change -(R : ℤ) + (u 2 : ℤ) = i 2
      rw [hu 2]
      ring

private theorem compact_transformed_sobolev (p : Profile CubicSite)
    (hp : Summable (fun i => bondPair infiniteC19 p p i))
    (f : CubicSite → ℝ) (hf : ∀ i, 0 ≤ f i) (hLip : ∀ i j, |f i - f j| ≤ ‖p i - p j‖)
    (t : Finset CubicSite) (ht : ∀ i ∉ t, f i = 0) (s : Finset CubicSite) :
    (∑ i ∈ s, f i ^ 6) ≤ 512 * (∑' i, bondPair infiniteC19 p p i) ^ 3 := by
  classical
  obtain ⟨o, n, hcover⟩ := exists_box (s ∪ t)
  let Q := (range n ×ˢ (range n ×ˢ range n)).map (boxEmbedding o)
  have hboundary (x y z : ℕ) (h : x = n ∨ y = n ∨ z = n) : f (boxSite o x y z) = 0 := by
    apply ht
    intro hi
    have hmem : boxSite o x y z ∈ Q := hcover (mem_union_right _ hi)
    obtain ⟨j, hj, he⟩ := mem_map.mp hmem
    change boxEmbedding o j = boxEmbedding o (x, y, z) at he
    rcases (boxEmbedding o).injective he with rfl
    have hmem₁ := mem_product.mp hj
    have hmem₂ := mem_product.mp hmem₁.2
    have hx := mem_range.mp hmem₁.1
    have hy := mem_range.mp hmem₂.1
    have hz := mem_range.mp hmem₂.2
    change x < n at hx
    change y < n at hy
    change z < n at hz
    rcases h with h | h | h <;> omega
  have hb := transformed_box_sobolev n o p f hf hLip
    (fun y z => hboundary n y z (Or.inl rfl))
    (fun x z => hboundary x n z (Or.inr (Or.inl rfl)))
    (fun x y => hboundary x y n (Or.inr (Or.inr rfl)))
  have hE : boxSum n (fun x y z => bondPair infiniteC19 p p (boxSite o x y z)) ≤
      ∑' i, bondPair infiniteC19 p p i := by
    have hs := hp.sum_le_tsum Q (fun i _ => native_bond_energy_nonneg p i)
    simpa only [Q, sum_map, boxEmbedding_apply, boxSum] using hs
  have hE₀ : 0 ≤ boxSum n (fun x y z => bondPair infiniteC19 p p (boxSite o x y z)) :=
    sum_nonneg fun _ _ => native_bond_energy_nonneg p _
  calc
    (∑ i ∈ s, f i ^ 6) ≤ ∑ i ∈ Q, f i ^ 6 :=
      sum_le_sum_of_subset_of_nonneg (fun _ hi => hcover (mem_union_left _ hi))
        fun i _ _ => by positivity
    _ = boxSum n (fun x y z => f (boxSite o x y z) ^ 6) := by
      simp only [Q, sum_map, boxEmbedding_apply, boxSum]
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE₀ hE 3) (by norm_num))

/-- A complex field that decays to zero and has finite C19 bond energy is
    in ℓ⁶. The proof cuts off small amplitudes, so it needs no ℓ² assumption
    on a long-range regulator tail. -/
theorem native_sobolev_sixth (p : Profile CubicSite)
    (hfar : Tendsto p cofinite (𝓝 0)) (hp : Summable (fun i => bondPair infiniteC19 p p i)) :
    Summable (fun i => ‖p i‖ ^ 6) ∧
      (∑' i, ‖p i‖ ^ 6) ≤ 512 * (∑' i, bondPair infiniteC19 p p i) ^ 3 := by
  classical
  let C := 512 * (∑' i, bondPair infiniteC19 p p i) ^ 3
  have hfinite (s : Finset CubicSite) : ∑ i ∈ s, ‖p i‖ ^ 6 ≤ C := by
    let f (δ : ℝ) (i : CubicSite) := max (‖p i‖ - δ) 0
    have hc : Continuous (fun δ => ∑ i ∈ s, f δ i ^ 6) :=
      continuous_finsetSum _ fun i _ => ((continuous_const.sub continuous_id).max
        continuous_const).pow 6
    have hl : Tendsto (fun δ => ∑ i ∈ s, f δ i ^ 6) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ i ∈ s, ‖p i‖ ^ 6)) := by
      simpa [f, max_eq_left (norm_nonneg _)] using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hd : 0 < δ := hδ
    have hn : Tendsto (fun i => ‖p i‖) cofinite (𝓝 (0 : ℝ)) := by simpa using hfar.norm
    have ht : {i | ¬ ‖p i‖ < δ}.Finite :=
      mem_cofinite.mp (hn.eventually (gt_mem_nhds hd))
    have hzero (i : CubicSite) (hi : i ∉ ht.toFinset) : f δ i = 0 := by
      have hlt : ‖p i‖ < δ := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        not_not] using hi
      exact max_eq_right (sub_nonpos.mpr hlt.le)
    have hLip (i j : CubicSite) : |f δ i - f δ j| ≤ ‖p i - p j‖ := by
      refine (abs_max_sub_max_le_abs (‖p i‖ - δ) (‖p j‖ - δ) 0).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact abs_norm_sub_norm_le _ _
    exact compact_transformed_sobolev p hp (f δ) (fun _ => le_max_right _ _) hLip
      ht.toFinset hzero s
  exact ⟨summable_of_sum_le (fun _ => by positivity) hfinite,
    Real.tsum_le_of_sum_le (fun _ => by positivity) hfinite⟩

private theorem stencil_far_zero (q : Profile CubicSite) (r : ℂ)
    (hq : Tendsto q cofinite (𝓝 r)) :
    Tendsto (stencil infiniteC19 q) cofinite (𝓝 0) := by
  have hshift (d : C19Neighbor) :
      Tendsto (fun i => q (infiniteC19.neighbor i d)) cofinite (𝓝 r) := by
    have hinj : Function.Injective (fun i => infiniteC19.neighbor i d) := by
      intro i j he
      simpa only [infiniteC19.neighbor_reverse] using
        congrArg (fun x => infiniteC19.neighbor x (c19Reverse d)) he
    exact hq.comp hinj.tendsto_cofinite
  have hterm (d : C19Neighbor) : Tendsto (fun i =>
      ((2 * c19Weight d : ℝ) : ℂ) * (q (infiniteC19.neighbor i d) - q i))
      cofinite (𝓝 0) := by
    simpa only [sub_self, mul_zero] using ((hshift d).sub hq).const_mul
      ((2 * c19Weight d : ℝ) : ℂ)
  change Tendsto (fun i => spectralRulerForce infiniteC19 q i) cofinite (𝓝 0)
  simpa only [spectralRulerForce, Complex.real_smul, sum_const_zero] using
    tendsto_finsetSum (univ : Finset C19Neighbor) (fun d _ => hterm d)

private theorem native_forces_far_zero (p c : Profile CubicSite)
    (hp : Tendsto p cofinite (𝓝 0)) (hc : Tendsto c cofinite (𝓝 19)) :
    Tendsto (psiForce infiniteC19 p c) cofinite (𝓝 0) ∧
    Tendsto (chiForce infiniteC19 p c) cofinite (𝓝 0) := by
  have hnp (q : Profile CubicSite) (r : ℂ) (hq : Tendsto q cofinite (𝓝 r)) :
      Tendsto (fun i => (Complex.normSq (q i) : ℂ)) cofinite (𝓝 (Complex.normSq r : ℂ)) :=
    (Complex.continuous_ofReal.comp Complex.continuous_normSq).continuousAt.tendsto.comp hq
  have hw : Continuous (fun a : ℂ => ((calibrationWell (Complex.normSq a) : ℝ) : ℂ)) := by
    unfold calibrationWell
    fun_prop
  have hcwell : Tendsto (fun i => ((calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ))
      cofinite (𝓝 0) := by
    have hx : ((calibrationWell (Complex.normSq (19 : ℂ)) : ℝ) : ℂ) = 0 := by
      norm_num [calibrationWell, Complex.normSq_apply]
    simpa only [hx, Function.comp_def] using hw.continuousAt.tendsto.comp hc
  have hstar (q : Profile CubicSite) (r : ℂ) (hq : Tendsto q cofinite (𝓝 r)) :
      Tendsto (fun i => star (q i)) cofinite (𝓝 (star r)) :=
    continuous_star.continuousAt.tendsto.comp hq
  have hcp : Tendsto (fun i => c i * p i) cofinite (𝓝 0) := by
    simpa only [mul_zero] using hc.mul hp
  have harea := stencil_far_zero _ 0 hcp
  have hspring := stencil_far_zero _ 19 hc
  have hcψ := (((hnp p 0 hp).add (hnp c 19 hc)).neg.mul hp).add
    (((hstar c 19 hc).mul harea).div_const 361)
  have hcχ := ((((hnp p 0 hp).add hcwell).neg.mul hc).add hspring).add
    (((hstar p 0 hp).mul harea).div_const 361)
  constructor
  · rw [funext (psiForce_explicit infiniteC19 p c)]
    simpa only [Complex.ofReal_add, mul_zero, div_zero, zero_div, add_zero] using hcψ
  · rw [funext (chiForce_explicit infiniteC19 p c)]
    have hz : Complex.normSq (0 : ℂ) = 0 := Complex.normSq_zero
    simpa only [Complex.ofReal_add, hz, Complex.ofReal_zero, zero_add, neg_zero, zero_mul,
      mul_zero, zero_div, add_zero] using hcχ

/-- The specified quiet far field persists under every exact native update.
    This removes decay as an independent assumption at later native layers. -/
theorem live_quiet_far_field (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (hp0 : Tendsto p0 cofinite (𝓝 0)) (hc0 : Tendsto c0 cofinite (𝓝 19))
    (hp1 : Tendsto p1 cofinite (𝓝 0)) (hc1 : Tendsto c1 cofinite (𝓝 19)) (n : ℕ) :
    let live := polarizedHistory h p0 c0 p1 c1
    Tendsto (live n).1 cofinite (𝓝 0) ∧ Tendsto (live n).2 cofinite (𝓝 19) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨hp0, hc0⟩
  | one => exact ⟨hp1, hc1⟩
  | more n h₀ h₁ =>
    obtain ⟨pold, cold⟩ := h₀
    obtain ⟨pnow, cnow⟩ := h₁
    obtain ⟨hpF, hcF⟩ := native_forces_far_zero _ _ pnow cnow
    have hψ := ((pnow.const_mul (2 : ℂ)).sub pold).add (hpF.const_mul ((h : ℂ) ^ 2))
    have hχ := ((cnow.const_mul (2 : ℂ)).sub cold).add (hcF.const_mul ((h : ℂ) ^ 2))
    have h₁₉ : (2 : ℂ) * 19 - 19 = 19 := by norm_num
    exact ⟨by simpa [polarizedHistory, scalarCenteredStep] using hψ,
      by simpa only [polarizedHistory, scalarCenteredStep, mul_zero, add_zero, h₁₉] using hχ⟩

end
end C19SchrodingerPoisson
