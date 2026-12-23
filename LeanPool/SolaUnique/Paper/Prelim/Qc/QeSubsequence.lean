/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs

import LeanPool.SolaUnique.Paper.Appendix.A1
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Capacity.Outer.Null

/-!
# Quasi everywhere convergent subsequences (`lem:qc#qe-subsequence`)

From the paper's proof: clause (q3) of `lem:qc`, taken over word for
word from `PLaplace.Paper.lem_qc`. The subsequence depends only on the sequence, so it is chosen
before the representatives, and the convergence holds for every choice of them. Convergence in
`W^{1,p}_loc(Q)` is convergence of the functions and of the gradients in `L^p(V)` for every open
`V` with compact closure in `Q`. The standing assumptions on `Ω` are hypotheses of
the clause on `closure Ω` only.
-/

public section

open Filter MeasureTheory TopologicalSpace Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem quasiEverywhere_tendsto_congr {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {S T : Set (Fin n → ℝ)} (hST : S ⊆ T)
    {k : ℕ → ℕ} {f g : (Fin n → ℝ) → ℝ} {a b : ℕ → (Fin n → ℝ) → ℝ}
    (hfg : QuasiEverywhereOn p S (fun x => f x = g x))
    (hab : ∀ j, QuasiEverywhereOn p S (fun x => a j x = b j x))
    (hlim : QuasiEverywhereOn p T (fun x => Tendsto (fun j => b (k j) x) atTop (𝓝 (g x)))) :
    QuasiEverywhereOn p S (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x))) := by
  refine isPolar_mono ?_ (isPolar_union hp hfg (isPolar_union hp (isPolar_iUnion hp hab) hlim))
  intro x hx
  by_cases he : f x = g x
  · right
    by_cases ha : ∀ j, a j x = b j x
    · right
      refine ⟨hST hx.1, fun ht => hx.2 ?_⟩
      simpa only [he, ha] using ht
    · push Not at ha
      obtain ⟨j, hj⟩ := ha
      exact Or.inl (Set.mem_iUnion.2 ⟨j, hx.1, hj⟩)
  · exact Or.inl ⟨hx.1, he⟩

private theorem localized_graph_convergence {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {V : Opens (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {u : ℕ → (Fin n → ℝ) → ℝ}
    {Gs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    {z : SobolevSpace V p} {v : ℕ → SobolevSpace V p}
    (hz : z.value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] w)
    (hzG : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] G)
    (hv : ∀ j, (v j).value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] u j)
    (hvG : ∀ j, (fun x => WithLp.ofLp ((v j).grad x)) =ᵐ[volume.restrict (V : Set (Fin n → ℝ))]
        Gs j)
    (hval : Tendsto (fun j => eLpNorm (u j - w) (ENNReal.ofReal p)
      (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hgrad : Tendsto (fun j => eLpNorm (Gs j - G) (ENNReal.ofReal p)
      (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 z) := by
  apply tendsto_of_sobolev_components
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    convert hval using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hv j, hz] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂]
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    let L := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
    have hlim : Tendsto (fun j => ENNReal.ofReal ‖L‖ * eLpNorm (Gs j - G) (ENNReal.ofReal p)
        (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hgrad (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun j => ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Lp.aestronglyMeasurable (v j).grad).sub (Lp.aestronglyMeasurable z.grad)) ?_ _
    filter_upwards [hvG j, hzG] with x h₁ h₂
    have he : L ((Gs j - G) x) = (⇑(v j).grad - ⇑z.grad) x := by
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, ← h₁, ← h₂]
      rfl
    rw [← he]
    exact L.le_opNorm _

/-- At step `j` the Sobolev norms for the first `j + 1` localizations are all small enough
for their capacitary level sets to be summable. Every fixed localization is eventually included. -/
private theorem simultaneous_whole_subsequence {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p)
    {z : ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p}
    {v : ℕ → ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p}
    {f : ℕ → (Fin n → ℝ) → ℝ} {a : ℕ → ℕ → (Fin n → ℝ) → ℝ}
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 (z i)))
    (hf : ∀ i, IsQuasiContinuousRep p (z i) (f i))
    (ha : ∀ i j, IsQuasiContinuousRep p (v i j) (a i j)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i,
      QuasiEverywhereOn p Set.univ (fun x => Tendsto (fun j => a i (k j) x) atTop (𝓝 (f i x))) := by
  obtain ⟨C, -, hC⟩ := capacity_superlevel_le_of_quasiContinuousRep hn hp
  let δ (j : ℕ) := (1 / 2 : ℝ) ^ j
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsmall (i j : ℕ) :
      ∀ᶠ m in atTop, C * (δ j) ^ (-p) * ‖v i m - z i‖ ^ p < δ j := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 (hv i)
    have hpow := ((Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto).comp hnorm
    rw [Real.zero_rpow hp0.ne'] at hpow
    have hmul := hpow.const_mul (C * (δ j) ^ (-p))
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds (hδ j))
  have hev (j : ℕ) : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (j + 1),
      C * (δ j) ^ (-p) * ‖v i m - z i‖ ^ p < δ j :=
    (eventually_all_finset _).2 fun i _ => hsmall i j
  obtain ⟨k, hk, hkj⟩ := extraction_forall_of_eventually hev
  refine ⟨k, hk, fun i => ?_⟩
  let A (j : ℕ) := {x | δ j < |a i (k j) x - f i x|}
  have hA (j : ℕ) (hij : i ≤ j) : capacity p (A j) ≤ (2⁻¹ : ENNReal) ^ j := by
    calc
      capacity p (A j) ≤ ENNReal.ofReal (C * (δ j) ^ (-p) * ‖v i (k j) - z i‖ ^ p) :=
        hC _ _ (Capacity.PR4_rep_sub hp (ha i (k j)) (hf i)) _ (hδ j)
      _ ≤ ENNReal.ofReal (δ j) :=
        ENNReal.ofReal_le_ofReal (hkj j i (Finset.mem_range.2 (Nat.lt_succ_of_le hij))).le
      _ = (2⁻¹ : ENNReal) ^ j := by
        dsimp [δ]
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
  have htail (m : ℕ) : {x | x ∈ Set.univ ∧ ¬ Tendsto (fun j => a i (k j) x) atTop (𝓝 (f i x))} ⊆
      ⋃ j, A (j + (m + i)) := by
    intro x hx
    by_contra hnmem
    apply hx.2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop (m + i)] with j hj
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Real.dist_eq]
    exact le_of_not_gt (fun h => hnmem (Set.mem_iUnion.2 ⟨l, h⟩))
  have hlim : Tendsto (fun m : ℕ => 2 * (2⁻¹ : ENNReal) ^ (m + i)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ENNReal) < 1))
      (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    rw [mul_zero] at h
    exact h.comp (tendsto_add_atTop_nat i)
  unfold QuasiEverywhereOn IsPolar
  refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) zero_le
  calc
    capacity p _ ≤ capacity p (⋃ j, A (j + (m + i))) := capacity_mono (htail m)
    _ ≤ ∑' j, capacity p (A (j + (m + i))) := Capacity.wholeCap_iUnion_le hp _
    _ ≤ ∑' j : ℕ, (2⁻¹ : ENNReal) ^ (j + (m + i)) :=
      tsum_le_tsum fun j => hA _ (by omega)
    _ = 2 * (2⁻¹ : ENNReal) ^ (m + i) := Capacity.PR4_tail_sum_eq _

/-- `lem:qc#qe-subsequence`: clause (q3) of `lem:qc`, on `closure Ω` and on
an open set `Q`. -/
theorem lem_qc.qe_subsequence {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- (q3) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ (w : SobolevSpace Ω p) (u : ℕ → SobolevSpace Ω p), Tendsto u atTop (𝓝 w) →
        ∃ k : ℕ → ℕ, StrictMono k ∧
          ∀ (f : (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → ℝ),
            IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
            (∀ j, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (u j) (a j)) →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
              (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x)))) ∧
    -- (q3) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
        (u : ℕ → (Fin n → ℝ) → ℝ) (Gs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w G →
      (∀ j, MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (u j) (Gs j)) →
      (∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
        closure (V : Set (Fin n → ℝ)) ⊆ Q →
        Tendsto (fun j => eLpNorm (u j - w) (ENNReal.ofReal p)
          (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (Gs j - G) (ENNReal.ofReal p)
          (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0)) →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ (f : (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → ℝ),
          IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
          f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
          (∀ j, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (a j)) →
          (∀ j, a j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u j) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
            (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x)))) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have hp' : 1 < p := one_lt_two.trans hp
  have hA := A1.{0} (n := n) hp hpn
  constructor
  · intro Ω hb _hc hL w u hu
    obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hb hL p
    obtain ⟨g, hg, -⟩ := hA.2.1.1 (E w)
    choose b hbq using fun j => (hA.2.1.1 (E (u j))).imp fun _ h => h.1
    obtain ⟨k, hk, hlim⟩ := hA.2.1.2 (E w) (fun j => E (u j))
      ((E.continuous.tendsto _).comp hu) g b hg hbq
    refine ⟨k, hk, fun f a hf ha => ?_⟩
    exact quasiEverywhere_tendsto_congr hp' (Set.subset_univ _)
      (hf.2.2 (E w) g (hE w).1 hg)
      (fun j => (ha j).2.2 (E (u j)) (b j) (hE (u j)).1 (hbq j)) hlim
  · intro Q w G u Gs hw hu hconv
    obtain ⟨K, hKc, hKQ, -, hKcov⟩ := W2_exists_exhaustion Q
    have hloc (i : ℕ) : ∃ U : Opens (Fin n → ℝ), K i ⊆ U ∧ (U : Set (Fin n → ℝ)) ⊆ Q ∧
        ∃ (z : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
          (v : ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p),
          z.value =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] w ∧
          (∀ j, (v j).value =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] u j) ∧
          Tendsto v atTop (𝓝 z) := by
      obtain ⟨V, hVo, hKV, hVQ, hVc⟩ :=
        exists_open_between_and_isCompact_closure (hKc i) Q.isOpen (hKQ i)
      let V' : Opens (Fin n → ℝ) := ⟨V, hVo⟩
      obtain ⟨ζ, hζ, hζc, hζV, -, U, hUo, hKU, hUV, hζU⟩ :=
        Capacity.Q5_exists_cutoff hVo (hKc i) hKV
      have hjet {v H} (hv : MemSobolevLoc Q p Fact.out v H) : MemSobolev V' p Fact.out v H :=
        ⟨hv.1 V' hVc hVQ, hv.2.1 V' hVc hVQ,
          hasWeakGradient_restrict (subset_closure.trans hVQ) hv.2.2
            EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
      obtain ⟨z, hz, hzG⟩ := exists_sobolev_of_memSobolev_fact (hjet hw)
      choose v hv hvG using fun j => exists_sobolev_of_memSobolev_fact (hjet (hu j))
      obtain ⟨L, hL⟩ := X8_exists_localize V' p hζ hζc hζV
      have hlocal (s : SobolevSpace V' p) {d : (Fin n → ℝ) → ℝ}
          (hs : s.value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] d) :
          (L s).value =ᵐ[volume.restrict U] d := by
        filter_upwards [ae_restrict_of_ae (s := U) (hL s),
          ae_mono (Measure.restrict_mono hUV le_rfl) hs, ae_restrict_mem hUo.measurableSet]
          with x hx hsx hxU
        simp only [hx, hζU x hxU, one_mul, hsx]
      exact ⟨⟨U, hUo⟩, hKU, hUV.trans (subset_closure.trans hVQ), L z, fun j => L (v j),
        hlocal z hz, fun j => hlocal (v j) (hv j),
        (L.continuous.tendsto _).comp
          (localized_graph_convergence hz hzG hv hvG (hconv V' hVc hVQ).1 (hconv V' hVc hVQ).2)⟩
    choose U hKU hUQ z v hz hv hlim using hloc
    choose g hg using fun i => (hA.2.1.1 (z i)).imp fun _ h => h.1
    choose b hbq using fun i j => (hA.2.1.1 (v i j)).imp fun _ h => h.1
    have hn : 0 < n := Nat.cast_pos.mp (zero_lt_one.trans (hp'.trans hpn))
    obtain ⟨k, hk, hklim⟩ := simultaneous_whole_subsequence hn hp' hlim hg hbq
    refine ⟨k, hk, ?_⟩
    intro f a hf hfw ha hau
    have hpatch (i : ℕ) : QuasiEverywhereOn p (U i : Set (Fin n → ℝ))
        (fun x => Tendsto (fun j => a (k j) x) atTop (𝓝 (f x))) := by
      have heq {d e r : (Fin n → ℝ) → ℝ}
          (hd : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) d)
          (he : IsQuasiContinuousOn p Set.univ e)
          (hdr : d =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] r)
          (her : e =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] r) :
          QuasiEverywhereOn p (U i : Set (Fin n → ℝ)) (fun x => d x = e x) := by
        have hres {S : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
            (hsub : (U i : Set (Fin n → ℝ)) ⊆ S) (hqc : IsQuasiContinuousOn p S F) :
            IsQuasiContinuousOn p (U i : Set (Fin n → ℝ)) F := by
          intro ε hε
          obtain ⟨O, hO, hOc, hcont⟩ := hqc ε hε
          exact ⟨O, hO, hOc, hcont.mono (Set.sdiff_subset_sdiff_left hsub)⟩
        have hdae : d =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] r :=
          ae_mono (Measure.restrict_mono (hUQ i) le_rfl) hdr
        exact hA.2.2.1 (U i) d e (hres (hUQ i) hd) (hres (Set.subset_univ _) he)
          (hdae.trans her.symm)
      have hgae : g i =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] (z i).value :=
        ae_restrict_of_ae (hg i).2
      refine quasiEverywhere_tendsto_congr hp' (Set.subset_univ _)
        (heq hf (hg i).1 hfw (hgae.trans (hz i))) ?_ (hklim i)
      intro j
      have hbae : b i j =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] (v i j).value :=
        ae_restrict_of_ae (hbq i j).2
      exact heq (ha j) (hbq i j).1 (hau j) (hbae.trans (hv i j))
    refine isPolar_mono ?_ (isPolar_iUnion hp' hpatch)
    intro x hx
    obtain ⟨i, hi⟩ := hKcov x hx.1
    exact Set.mem_iUnion.2 ⟨i, hKU i hi, hx.2⟩

end PLaplace.Paper

end
