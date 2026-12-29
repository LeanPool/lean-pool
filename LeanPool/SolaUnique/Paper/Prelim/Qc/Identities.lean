/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz

import LeanPool.SolaUnique.Paper.Appendix.A1
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Capacity.Outer.Null
import LeanPool.SolaUnique.Library.Sobolev.Product.Global
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz

/-!
# The algebra of representatives (`lem:qc#identities`)

From the paper's proof: clause (q4) of `lem:qc`, taken over word for
word from `PLaplace.Paper.lem_qc`. `F(w)` and `w v` are Sobolev functions again (Lemma
`lem:chain`), which the paper uses silently; the statement asserts it. The vanishing clause holds
without boundedness (by truncation); the product rule assumes `w, v ∈ L^∞(Ω)`, resp.
`w, v ∈ L^∞_loc(Q)`, and the bound `|w̃| ≤ ‖w‖_∞` assumes only `w ∈ L^∞`. The standing
assumptions on `Ω` are hypotheses of the clause on `closure Ω` only.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PLaplace.Paper

private theorem quasiContinuous_restrict {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S T : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hST : S ⊆ T)
    (hf : IsQuasiContinuousOn p T f) : IsQuasiContinuousOn p S f := by
  intro ε hε
  obtain ⟨O, hO, hcap, hcont⟩ := hf ε hε
  exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hST)⟩

private theorem quasiContinuous_comp {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) (hf : IsQuasiContinuousOn p S f) :
    IsQuasiContinuousOn p S (F ∘ f) := by
  intro ε hε
  obtain ⟨O, hO, hcap, hcont⟩ := hf ε hε
  exact ⟨O, hO, hcap, hF.comp_continuousOn hcont⟩

private theorem quasiContinuous_comp₂ {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ} {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hf : IsQuasiContinuousOn p S f) (hg : IsQuasiContinuousOn p S g) :
    IsQuasiContinuousOn p S (fun x => F (f x, g x)) := by
  intro ε hε
  obtain ⟨O, hO, hOc, hfo⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨U, hU, hUc, hgu⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨O ∪ U, hO.union hU, ?_, ?_⟩
  · calc
      capacity p (O ∪ U) ≤ capacity p O + capacity p U := capacity_union_le hp O U
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hOc hUc
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
          add_halves]
  · exact hF.comp_continuousOn
      ((hfo.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).prodMk
        (hgu.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right)))

private theorem ae_abs_le_essSup {n : ℕ} {μ : Measure (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

private theorem exists_sobolev_comp_on_finite {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {V : Opens (Fin n → ℝ)} [IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ)))]
    (v : SobolevSpace V p) {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F) :
    ∃ z : SobolevSpace V p, z.value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] (F ∘ ⇑v.value) := by
  have hs : MemLp (fun x => F (v.value x) - F 0) (ENNReal.ofReal p)
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    (Lp.memLp v.value).of_le_mul (c := K)
      ((hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.value)).sub
        aestronglyMeasurable_const)
      (Eventually.of_forall fun x => by
        simpa only [dist_eq_norm, sub_zero] using hF.dist_le_mul (v.value x) 0)
  have hLp : MemLp (F ∘ ⇑v.value) (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) := by
    convert hs.add (memLp_const (F 0)) using 1
    funext x
    simp
  obtain ⟨z, hz, -⟩ := exists_sobolev_of_memSobolev_fact
    (lipschitz_comp_jet Fact.out (memSobolev_of_sobolevSpace v) hF hLp)
  exact ⟨z, hz⟩

/-- A representative on the closure can be installed pointwise in a whole-space representative.
Their difference is confined to a polar set, so this preserves quasi continuity. -/
private theorem install_closure_values {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hg : IsQuasiContinuousOn p Set.univ g)
    (hfg : QuasiEverywhereOn p S (fun x => f x = g x)) :
    ∃ F : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p Set.univ F ∧ F =ᵐ[volume] g ∧ Set.EqOn F f S := by
  classical
  let F (x : Fin n → ℝ) := if x ∈ S then f x else g x
  let B := {x | x ∈ S ∧ f x ≠ g x}
  have hEq {x} (hx : x ∉ B) : F x = g x := by
    by_cases h : x ∈ S
    · exact (ite_eq_left h).trans (not_not.mp (fun hne => hx ⟨h, hne⟩))
    · exact ite_eq_right h
  have hBvol : volume B = 0 := le_antisymm ((Capacity.volume_le_wholeCap hp B).trans_eq hfg) bot_le
  have hAe : ∀ᵐ x ∂volume, x ∉ B := ae_iff.2 (by simpa using hBvol)
  refine ⟨F, ?_, hAe.mono fun _ hx => hEq hx, fun _ hx => ite_eq_left hx⟩
  intro ε hε
  obtain ⟨O, _, hOc, hcont⟩ := hg ε hε
  have hsmall := (capacity_union_polar_le hp O hfg).trans_lt hOc
  rw [Capacity.wholeCap_eq_iInf_open hp (O ∪ B)] at hsmall
  simp only [iInf_lt_iff] at hsmall
  obtain ⟨U, hU, hOU, hUc⟩ := hsmall
  refine ⟨U, hU, hUc, (hcont.mono ?_).congr ?_⟩
  · exact fun x hx => ⟨hx.1, fun h => hx.2 (hOU (Or.inl h))⟩
  · exact fun x hx => hEq (fun h => hx.2 (hOU (Or.inr h)))

private theorem quasiEverywhere_eq_trans {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S T : Set (Fin n → ℝ)} {f g h : (Fin n → ℝ) → ℝ} (hST : S ⊆ T)
    (hfg : QuasiEverywhereOn p S (fun x => f x = g x))
    (hgh : QuasiEverywhereOn p T (fun x => g x = h x)) :
    QuasiEverywhereOn p S (fun x => f x = h x) := by
  refine isPolar_mono ?_ (isPolar_union hp hfg hgh)
  intro x hx
  by_cases he : f x = g x
  · exact Or.inr ⟨hST hx.1, fun h' => hx.2 (he.trans h')⟩
  · exact Or.inl ⟨hx.1, he⟩

private theorem quasiEverywhere_abs_le_of_clamp_eq {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : QuasiEverywhereOn p S (fun x => f x = max (-k) (min (f x) k))) :
    QuasiEverywhereOn p S (fun x => |f x| ≤ k) := by
  refine isPolar_mono ?_ h
  intro x hx
  refine ⟨hx.1, fun he => hx.2 (abs_le.2 ?_)⟩
  exact ⟨(le_max_left _ _).trans_eq he.symm, he.trans_le (max_le (by linarith) (min_le_right _ _))⟩

private theorem zero_on_pos_of_trunc_product_zero {a b : ℝ}
    (h : min |a| 1 * max (min b 1) 0 = 0) (hb : 0 < b) : a = 0 := by
  have hpos : 0 < max (min b 1) 0 :=
    (lt_min hb zero_lt_one).trans_le (le_max_left _ _)
  have ha := (mul_eq_zero.mp h).resolve_right hpos.ne'
  by_contra hne
  exact (lt_min (abs_pos.mpr hne) zero_lt_one).ne' ha

private theorem identities_open {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (Q : Opens (Fin n → ℝ)) (w v : (Fin n → ℝ) → ℝ) (Gw Gv : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w Gw →
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) v Gv →
      ∀ fw fv : (Fin n → ℝ) → ℝ,
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fw →
        fw =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fv →
        fv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v →
      (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fs →
        fs =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x + v x) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fs x = fw x + fv x)) ∧
      (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => F (w x)) G) ∧
        ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fF →
          fF =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => F (w x)) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fF x = F (fw x))) ∧
      ((∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp w ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => w x * v x) G) ∧
        ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fwv →
          fwv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x * v x) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fwv x = fw x * fv x)) ∧
      (MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => |fw x| ≤ (eLpNorm w ⊤ (volume.restrict (Q : Set (Fin n → ℝ)))).toReal)) ∧
      ((∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 < v x → w x = 0) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => 0 < fv x → fw x = 0)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have hp' : 1 < p := one_lt_two.trans hp
  have hA := A1.{0} (n := n) hp hpn
  intro Q w v Gw Gv hw hv fw fv hfw hfwa hfv hfva
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fs hfs hfsa
    have hq := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 + x.2)
      (continuous_fst.add continuous_snd) hfw hfv
    apply hA.2.2.1 Q fs _ hfs hq
    filter_upwards [hfsa, hfwa, hfva] with x hx h₁ h₂
    rw [hx, h₁, h₂]
  · intro K F hF
    refine ⟨⟨_, lipschitz_comp_locJet Fact.out hw hF⟩, ?_⟩
    intro fF hfF hfFa
    exact hA.2.2.1 Q fF _ hfF (quasiContinuous_comp hF.continuous hfw)
      (hfFa.trans (hfwa.fun_comp F).symm)
  · intro bw bv
    refine ⟨⟨_, (bounded_mul_locJet Fact.out hw hv bw bv).1⟩, ?_⟩
    intro fz hfz hfza
    have hq := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 * x.2)
      (continuous_fst.mul continuous_snd) hfw hfv
    apply hA.2.2.1 Q fz _ hfz hq
    filter_upwards [hfza, hfwa, hfva] with x hx h₁ h₂
    rw [hx, h₁, h₂]
  · intro bw
    let k := (eLpNorm w ⊤ (volume.restrict (Q : Set (Fin n → ℝ)))).toReal
    let T (t : ℝ) := max (-k) (min t k)
    have hT : Continuous T := continuous_const.max (continuous_id.min continuous_const)
    have hEq : fw =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (T ∘ fw) := by
      filter_upwards [hfwa, ae_abs_le_essSup bw] with x hx hle
      change fw x = max (-k) (min (fw x) k)
      rw [hx, min_eq_left (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
    have hq := hA.2.2.1 Q fw (T ∘ fw) hfw (quasiContinuous_comp hT hfw) hEq
    exact quasiEverywhere_abs_le_of_clamp_eq ENNReal.toReal_nonneg hq
  · intro hzero
    let F (t : ℝ) := min |t| 1
    let H (t : ℝ) := max (min t 1) 0
    have hF : Continuous F := continuous_abs.min continuous_const
    have hH : Continuous H := (continuous_id.min continuous_const).max continuous_const
    have hq := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 * x.2)
      (continuous_fst.mul continuous_snd) (quasiContinuous_comp hF hfw) (quasiContinuous_comp
          hH hfv)
    have hEq : (fun x => F (fw x) * H (fv x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        (fun _ => 0) := by
      filter_upwards [hfwa, hfva, hzero] with x h₁ h₂ hx
      rw [h₁, h₂]
      by_cases hxv : 0 < v x
      · simp [F, hx hxv]
      · have hs : min (v x) 1 ≤ 0 := (min_le_left _ _).trans (le_of_not_gt hxv)
        simp [H, max_eq_right hs]
    have hqe := hA.2.2.1 Q _ _ hq
      (isQuasiContinuousOn_of_continuous hp' _ continuous_const) hEq
    refine isPolar_mono ?_ hqe
    exact fun x hx => ⟨hx.1, fun he => hx.2 (zero_on_pos_of_trunc_product_zero he)⟩

/-- Extension of Sobolev functions on `Ω` to a neighbourhood `N` of the closure, together with the
comparison of quasi continuous functions on `N` with representatives on the closure. -/
private theorem exists_closure_extensions {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (Ω : Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ (N : Opens (Fin n → ℝ)) (T : SobolevSpace Ω p → SobolevSpace N p)
      (D : SobolevSpace N p → SobolevSpace Ω p),
      IsFiniteMeasure (volume.restrict (N : Set (Fin n → ℝ))) ∧ (Ω : Set (Fin n → ℝ)) ⊆ N ∧
      (∀ z, (D z).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] z.value) ∧
      (∀ b, (T b).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b.value) ∧
      (∀ b, MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        MemLp (T b).value ⊤ (volume.restrict (N : Set (Fin n → ℝ)))) ∧
      (∀ (z : SobolevSpace N p) (b : SobolevSpace Ω p) (g r : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (N : Set (Fin n → ℝ)) g →
        g =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] z.value →
        z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b.value →
        IsQuasiRepOn p Problem.neumann Ω hb hL b r →
        QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => r x = g x)) ∧
      ∀ (b : SobolevSpace Ω p) (f : (Fin n → ℝ) → ℝ),
        IsQuasiRepOn p Problem.neumann Ω hb hL b f →
        ∃ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (N : Set (Fin n → ℝ)) g ∧
          g =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (T b).value ∧
            Set.EqOn g f (closure (Ω : Set (Fin n → ℝ))) := by
  have hp' : 1 < p := one_lt_two.trans hp
  have hA := A1.{0} (n := n) hp hpn
  let S := closure (Ω : Set (Fin n → ℝ))
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨N₀, hNo, hSN, _, hNc⟩ :=
    exists_open_between_and_isCompact_closure hSc isOpen_univ (Set.subset_univ S)
  let N : Opens (Fin n → ℝ) := ⟨N₀, hNo⟩
  have hΩN : (Ω : Set (Fin n → ℝ)) ⊆ N := subset_closure.trans hSN
  have : IsFiniteMeasure (volume.restrict (N : Set (Fin n → ℝ))) :=
      P4_isFiniteMeasure_restrict hNc
  obtain ⟨ζ, hζ, hζc, hζN, -, U₀, hUo, hSU, hUN, hζU⟩ :=
    Capacity.Q5_exists_cutoff hNo hSc hSN
  let U : Opens (Fin n → ℝ) := ⟨U₀, hUo⟩
  have hΩU : (Ω : Set (Fin n → ℝ)) ⊆ U := subset_closure.trans hSU
  obtain ⟨L, hLoc⟩ := X8_exists_localize N p hζ hζc hζN
  obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hb hL p
  obtain ⟨R, hR⟩ := exists_sobolev_restrict (V := N) (U := ⊤) (by simp) p
  obtain ⟨D, hD⟩ := exists_sobolev_restrict (V := Ω) (U := N) hΩN p
  have hres {a b : (Fin n → ℝ) → ℝ}
      (h : a =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] b) :
      a =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b :=
    ae_mono (Measure.restrict_mono hΩN le_rfl) h
  have hcompare (z : SobolevSpace N p) (b : SobolevSpace Ω p) {g r : (Fin n → ℝ) → ℝ}
      (hg : IsQuasiContinuousOn p (N : Set (Fin n → ℝ)) g)
      (hgz : g =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] z.value)
      (hz : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b.value)
      (hr : IsQuasiRepOn p Problem.neumann Ω hb hL b r) :
      QuasiEverywhereOn p S (fun x => r x = g x) := by
    obtain ⟨q, hq, -⟩ := hA.2.1.1 (L z)
    have hLU : (L z).value =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] z.value := by
      filter_upwards [ae_restrict_of_ae (s := (U : Set (Fin n → ℝ))) (hLoc z),
        ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
      simp only [hx, hζU x hxU, one_mul]
    have hLΩ : (L z).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] z.value :=
      ae_mono (Measure.restrict_mono hΩU le_rfl) hLU
    have hqL : q =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] (L z).value := ae_restrict_of_ae hq.2
    have hgU : g =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] z.value :=
      ae_mono (Measure.restrict_mono hUN le_rfl) hgz
    exact quasiEverywhere_eq_trans hp' hSU (hr.2.2 (L z) q (hLΩ.trans hz) hq)
      (hA.2.2.1 U q g (quasiContinuous_restrict (Set.subset_univ _) hq.1)
        (quasiContinuous_restrict hUN hg) (hqL.trans (hLU.trans hgU.symm)))
  have hext (b : SobolevSpace Ω p) (f : (Fin n → ℝ) → ℝ)
      (hf : IsQuasiRepOn p Problem.neumann Ω hb hL b f) :
      ∃ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (N : Set (Fin n → ℝ)) g ∧
        g =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (R (E b)).value ∧ Set.EqOn g f S := by
    obtain ⟨q, hq, -⟩ := hA.2.1.1 (E b)
    obtain ⟨g, hg, hgq, hgf⟩ := install_closure_values hp' hq.1 (hf.2.2 (E b) q (hE b).1 hq)
    have hgb : g =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (E b).value :=
      ae_restrict_of_ae (hgq.trans hq.2)
    exact ⟨g, quasiContinuous_restrict (Set.subset_univ _) hg, hgb.trans (hR (E b)).symm, hgf⟩
  have hbounded (b : SobolevSpace Ω p)
      (hb' : MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
      MemLp (R (E b)).value ⊤ (volume.restrict (N : Set (Fin n → ℝ))) := by
    let k := (eLpNorm b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
    have hk : 0 ≤ k := ENNReal.toReal_nonneg
    have hb₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), -k ≤ b.value x ∧ b.value x ≤ k :=
      (ae_abs_le_essSup hb').mono fun _ hx => abs_le.mp hx
    have hEb := (hE b).2.2.2.1 (-k) k hb₀
    refine MemLp.of_bound (Lp.aestronglyMeasurable _) k ?_
    filter_upwards [ae_restrict_of_ae (s := (N : Set (Fin n → ℝ))) hEb, hR (E b)] with x h₁ h₂
    rw [h₂, Real.norm_eq_abs]
    exact abs_le.2 ⟨by simpa only [min_eq_left (neg_nonpos.mpr hk)] using h₁.1,
      by simpa only [max_eq_left hk] using h₁.2⟩
  exact ⟨N, fun b => R (E b), D, inferInstance, hΩN, hD, fun b => (hres (hR (E b))).trans (hE b).1,
    hbounded, fun z b _ _ => hcompare z b, hext⟩

/-- The clause of (q4) on `closure Ω`. -/
private theorem identities_closure {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (Ω : Opens (Fin n → ℝ))
      (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
      (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
    ∀ (w v : SobolevSpace Ω p) (fw fv : (Fin n → ℝ) → ℝ),
      IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w fw →
      IsQuasiRepOn p Problem.neumann Ω hΩb hΩL v fv →
      (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (w + v) fs →
        QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fs x = fw x + fv x)) ∧
      (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
        (∃ Fw : SobolevSpace Ω p,
          Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x))) ∧
        ∀ (Fw : SobolevSpace Ω p),
          Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x)) →
        ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL Fw fF →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fF x = F (fw x))) ∧
      (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∃ wv : SobolevSpace Ω p,
          wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => w.value x * v.value x)) ∧
        ∀ (wv : SobolevSpace Ω p),
          wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w.value x * v.value x) →
          ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL wv fwv →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
              (fun x => fwv x = fw x * fv x)) ∧
      (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
          (fun x => |fw x| ≤
            (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal)) ∧
      ((∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 < v.value x → w.value x = 0) →
        QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => 0 < fv x → fw x = 0)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  have hp' : 1 < p := one_lt_two.trans hp
  intro Ω hb hc hL w v fw fv hfw hfv
  let S := closure (Ω : Set (Fin n → ℝ))
  obtain ⟨N, T, D, _, hΩN, hD, hT, hbounded, hcompare, hext⟩ :=
    exists_closure_extensions hp hpn Ω hb hL
  have hres {a b : (Fin n → ℝ) → ℝ}
      (h : a =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] b) :
      a =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b :=
    ae_mono (Measure.restrict_mono hΩN le_rfl) h
  let W := T w
  let V := T v
  obtain ⟨g, hg, hgW, hgw⟩ := hext w fw hfw
  obtain ⟨a, ha, haV, hav⟩ := hext v fv hfv
  have hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := hT w
  have hV : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := hT v
  have hcomp (K : NNReal) (F : ℝ → ℝ) (hF : LipschitzWith K F) :
      (∃ z : SobolevSpace Ω p, z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => F (w.value x))) ∧
      ∀ (z : SobolevSpace Ω p),
        z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x)) →
        ∀ fz, IsQuasiRepOn p Problem.neumann Ω hb hL z fz →
          QuasiEverywhereOn p S (fun x => fz x = F (fw x)) := by
    obtain ⟨Z, hZ⟩ := exists_sobolev_comp_on_finite W hF
    have hZΩ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x)) :=
      (hres hZ).trans (hW.fun_comp F)
    refine ⟨⟨D Z, (hD Z).trans hZΩ⟩, ?_⟩
    intro z hz fz hfz
    have hqe := hcompare Z z _ _ (quasiContinuous_comp hF.continuous hg)
      ((hgW.fun_comp F).trans hZ.symm) (hZΩ.trans hz.symm) hfz
    refine isPolar_mono ?_ hqe
    exact fun x hx => ⟨hx.1, fun he => hx.2 (by simpa only [Function.comp_apply, hgw hx.1]
        using he)⟩
  refine ⟨?_, hcomp, ?_, ?_, ?_⟩
  · intro fs hfs
    have hsum : (fun x => g x + a x) =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] (W + V).value := by
      filter_upwards [hgW, haV, Lp.coeFn_add W.value V.value] with x hx hy hz
      change g x + a x = (⇑(W.value + V.value)) x
      rw [hx, hy, hz]
      rfl
    have hsumΩ : (W + V).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w + v).value := by
      filter_upwards [hres hsum.symm, hres hgW, hres haV, hW, hV, Lp.coeFn_add w.value v.value]
        with x h₁ h₂ h₃ h₄ h₅ h₆
      change (W + V).value x = (⇑(w.value + v.value)) x
      change g x = W.value x at h₂
      change a x = V.value x at h₃
      rw [h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply]
    have hqc := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 + x.2)
      (continuous_fst.add continuous_snd) hg ha
    refine isPolar_mono ?_ (hcompare (W + V) (w + v) _ _ hqc hsum hsumΩ hfs)
    exact fun x hx => ⟨hx.1, fun he => hx.2 (by simpa only [hgw hx.1, hav hx.1] using he)⟩
  · intro hw hv
    obtain ⟨Z, hZ, -⟩ := exists_sobolev_of_memSobolev_fact
      (bounded_mul_jet Fact.out (memSobolev_of_sobolevSpace W) (memSobolev_of_sobolevSpace V)
        (hbounded w hw) (hbounded v hv)).1
    have hZΩ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => w.value x * v.value x) := by
      filter_upwards [hres hZ, hW, hV] with x hx h₁ h₂
      rwa [h₁, h₂] at hx
    refine ⟨⟨D Z, (hD Z).trans hZΩ⟩, ?_⟩
    intro z hz fz hfz
    have hqc := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 * x.2)
      (continuous_fst.mul continuous_snd) hg ha
    have hga : (fun x => g x * a x) =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] Z.value := by
      filter_upwards [hgW, haV, hZ] with x h₁ h₂ hx
      rw [h₁, h₂, hx]
    refine isPolar_mono ?_ (hcompare Z z _ _ hqc hga (hZΩ.trans hz.symm) hfz)
    exact fun x hx => ⟨hx.1, fun he => hx.2 (by simpa only [hgw hx.1, hav hx.1] using he)⟩
  · intro hw
    let k := (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
    have hT : LipschitzWith 1 (fun t : ℝ => max (-k) (min t k)) :=
      (LipschitzWith.id.min_const k).const_max (-k)
    have hTw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (-k) (min (w.value x) k)) :=
      (ae_abs_le_essSup hw).mono fun x hx => by
        change |w.value x| ≤ k at hx
        change w.value x = max (-k) (min (w.value x) k)
        rw [min_eq_left (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
    exact quasiEverywhere_abs_le_of_clamp_eq ENNReal.toReal_nonneg ((hcomp 1 _ hT).2 w hTw fw hfw)
  · intro hzero
    let F (t : ℝ) := min |t| 1
    let H (t : ℝ) := max (min t 1) 0
    have hF : LipschitzWith 1 F := by
      simpa only [F, Real.norm_eq_abs] using
        (lipschitzWith_one_norm (E := ℝ)).min_const 1
    have hH : LipschitzWith 1 H := (LipschitzWith.id.min_const 1).max_const 0
    obtain ⟨Zw, hZw⟩ := exists_sobolev_comp_on_finite W hF
    obtain ⟨Zv, hZv⟩ := exists_sobolev_comp_on_finite V hH
    have hbw : MemLp Zw.value ⊤ (volume.restrict (N : Set (Fin n → ℝ))) := by
      refine MemLp.of_bound (Lp.aestronglyMeasurable _) 1 ?_
      filter_upwards [hZw] with x hx
      rw [hx, Function.comp_apply, Real.norm_eq_abs]
      exact abs_le.2 ⟨(by norm_num : -(1 : ℝ) ≤ 0).trans (le_min (abs_nonneg _) zero_le_one),
        min_le_right _ _⟩
    have hbv : MemLp Zv.value ⊤ (volume.restrict (N : Set (Fin n → ℝ))) := by
      refine MemLp.of_bound (Lp.aestronglyMeasurable _) 1 ?_
      filter_upwards [hZv] with x hx
      rw [hx, Function.comp_apply, Real.norm_eq_abs]
      exact abs_le.2 ⟨(by norm_num : -(1 : ℝ) ≤ 0).trans (le_max_right _ _),
        max_le (min_le_right _ _) zero_le_one⟩
    obtain ⟨Z, hZ, -⟩ := exists_sobolev_of_memSobolev_fact
      (bounded_mul_jet Fact.out (memSobolev_of_sobolevSpace Zw) (memSobolev_of_sobolevSpace Zv)
        hbw hbv).1
    have hzeroΩ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        ((0 : SobolevSpace Ω p).value) := by
      filter_upwards [hres hZ, hres hZw, hres hZv, hW, hV, hzero,
        Lp.coeFn_zero (E := ℝ) (p := ENNReal.ofReal p) (μ := volume.restrict (Ω : Set (Fin n →
            ℝ)))]
        with x hz h₁ h₂ h₃ h₄ hx h₀
      change ((0 : SobolevSpace Ω p).value x) = 0 at h₀
      rw [hz, h₁, h₂, Function.comp_apply, Function.comp_apply, h₃, h₄, h₀]
      by_cases hxv : 0 < v.value x
      · simp [F, hx hxv]
      · have hs : min (v.value x) 1 ≤ 0 := (min_le_left _ _).trans (le_of_not_gt hxv)
        simp [H, max_eq_right hs]
    have hqz := quasiContinuous_comp₂ hp' (F := fun x : ℝ × ℝ => x.1 * x.2)
      (continuous_fst.mul continuous_snd) (quasiContinuous_comp hF.continuous hg)
      (quasiContinuous_comp hH.continuous ha)
    have hae : (fun x => F (g x) * H (a x)) =ᵐ[volume.restrict (N : Set (Fin n → ℝ))] Z.value
        := by
      filter_upwards [hgW, haV, hZw, hZv, hZ] with x h₁ h₂ h₃ h₄ hz
      rw [hz, h₃, h₄, Function.comp_apply, Function.comp_apply, h₁, h₂]
    have hClosure := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL
    obtain ⟨f₀, hf₀, -⟩ := hClosure.1 (0 : SobolevSpace Ω p)
    have hq₁ := hcompare Z 0 _ _ hqz hae hzeroΩ hf₀
    have h0ae : (fun _ : Fin n → ℝ => (0 : ℝ)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (0 : SobolevSpace Ω p).value := (Lp.coeFn_zero _ _ _).symm
    have hq₂ := hClosure.2 0 (fun _ => 0) continuous_const.continuousOn h0ae f₀ hf₀
    refine isPolar_mono ?_ (isPolar_union hp' hq₁ hq₂)
    intro x hx
    by_cases he : f₀ x = F (g x) * H (a x)
    · exact Or.inr ⟨hx.1, fun he' => hx.2 (fun hpos => by
        have hprod := he.symm.trans he'
        rw [hgw hx.1, hav hx.1] at hprod
        exact zero_on_pos_of_trunc_product_zero hprod hpos)⟩
    · exact Or.inl ⟨hx.1, he⟩

/-- `lem:qc#identities`: clause (q4) of `lem:qc`, on `closure Ω` and on an
open set `Q`. -/
theorem lem_qc.identities {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- (q4) on `closure Ω`
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ (w v : SobolevSpace Ω p) (fw fv : (Fin n → ℝ) → ℝ),
        IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w fw →
        IsQuasiRepOn p Problem.neumann Ω hΩb hΩL v fv →
        (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (w + v) fs →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fs x = fw x + fv x)) ∧
        (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
          (∃ Fw : SobolevSpace Ω p,
            Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x))) ∧
          ∀ (Fw : SobolevSpace Ω p),
            Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => F (w.value x)) →
          ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL Fw fF →
            QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => fF x = F (fw x))) ∧
        (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          (∃ wv : SobolevSpace Ω p,
            wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              (fun x => w.value x * v.value x)) ∧
          ∀ (wv : SobolevSpace Ω p),
            wv.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w.value x * v.value x) →
            ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL wv fwv →
              QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
                (fun x => fwv x = fw x * fv x)) ∧
        (MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ)))
            (fun x => |fw x| ≤
              (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal)) ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 < v.value x → w.value x = 0) →
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => 0 < fv x → fw x = 0))) ∧
    -- (q4) on an open set `Q`
    (∀ (Q : Opens (Fin n → ℝ)) (w v : (Fin n → ℝ) → ℝ) (Gw Gv : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) w Gw →
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) v Gv →
      ∀ fw fv : (Fin n → ℝ) → ℝ,
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fw →
        fw =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fv →
        fv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v →
      (∀ fs : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fs →
        fs =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x + v x) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fs x = fw x + fv x)) ∧
      (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => F (w x)) G) ∧
        ∀ fF : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fF →
          fF =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => F (w x)) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fF x = F (fw x))) ∧
      ((∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp w ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∀ V : Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ Q → MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
        (∃ G : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => w x * v x) G) ∧
        ∀ fwv : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fwv →
          fwv =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => w x * v x) →
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => fwv x = fw x * fv x)) ∧
      (MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => |fw x| ≤ (eLpNorm w ⊤ (volume.restrict (Q : Set (Fin n → ℝ)))).toReal)) ∧
      ((∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 < v x → w x = 0) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => 0 < fv x → fw x = 0))) := by
  exact ⟨identities_closure p hp hpn, identities_open p hp hpn⟩

end PLaplace.Paper

end
