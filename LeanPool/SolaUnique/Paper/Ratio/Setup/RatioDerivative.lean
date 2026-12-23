/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Library.Common.WeakGradient
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Sobolev derivative of the ratio (`lem:setup#ratio-derivative`)

Clause (ii) of Lemma `lem:setup`:
"`t ∈ W^{1,s}_loc(Q')` for every `1 ≤ s < s*`, and `S Dt = Z` holds almost everywhere in `Q'`."

The clause (ii) of `lem_setup`, word for word, in the setting `IsRatioSetting` (`eq:UVS`):
the weak gradient of `t` is given as `Z / S`, i.e. `S Dt = Z` (`S ≥ 2` a.e. in `Q'`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace PLaplace.Paper

private theorem quotient_fderiv (z d : Fin 2 → ℝ) (hz : z 0 + z 1 ≠ 0) :
    fderiv ℝ (fun y : Fin 2 → ℝ => y 0 / (y 0 + y 1)) z d =
      ((1 - z 0 / (z 0 + z 1)) * d 0 - (z 0 / (z 0 + z 1)) * d 1) /
        (z 0 + z 1) := by
  let F : (Fin 2 → ℝ) → ℝ := fun y => y 0 / (y 0 + y 1)
  have hc (j : Fin 2) : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff
  have hF : ContDiffAt ℝ 1 F z :=
    (hc 0).contDiffAt.div ((hc 0).add (hc 1)).contDiffAt hz
  have hf := hF.differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add z
  have hAt : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  have hcomp := hAt.comp_hasDerivAt 0 hline
  have hcoord (j : Fin 2) : HasDerivAt (fun t : ℝ => z j + t * d j) (d j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (d j)).const_add (z j)
  have hdiv := (hcoord 0).fun_div ((hcoord 0).add (hcoord 1)) (by simpa using hz)
  have heq : fderiv ℝ F z d =
      (d 0 * (z 0 + z 1) - z 0 * (d 0 + d 1)) / (z 0 + z 1) ^ 2 := by
    simpa [F] using hcomp.deriv.symm.trans hdiv.deriv
  change fderiv ℝ F z d = _
  rw [heq]
  field_simp
  ring

/-- `lem:setup#ratio-derivative`: in the setting `eq:UVS`,
`t ∈ W^{1,s}_loc(Q')` for every `1 ≤ s < s*`, with weak gradient `Z / S`. -/
theorem lem_setup.ratio_derivative {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q' s hs (ratioT v₁ v₂ cStar)
        (fun x => (ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) := by
  intro s hs hsStar
  let U := ratioU v₁ cStar
  let V := ratioV v₂ cStar
  let pair : (Fin n → ℝ) → (Fin 2 → ℝ) := fun x => ![U x, V x]
  let grad : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ) := ![H₁, H₂]
  let positive : Opens (Fin 2 → ℝ) :=
    ⟨univ.pi (fun _ => Ioi (1 / 2 : ℝ)), isOpen_set_pi finite_univ
      (fun _ _ => isOpen_Ioi)⟩
  let F : (Fin 2 → ℝ) → ℝ := fun z => z 0 / (z 0 + z 1)
  have hsub : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  obtain ⟨hU, hV⟩ := hset.gradients s hs hsStar
  have hjets (j : Fin 2) : MemSobolevLoc Q' s hs (fun x => pair x j) (grad j) := by
    fin_cases j
    · exact P1_locJet_restrict hU hsub
    · exact P1_locJet_restrict hV hsub
  have hrange (z : Fin 2 → ℝ)
      (hz : ∀ ε : ℝ, 0 < ε →
        volume.restrict (Q' : Set (Fin n → ℝ)) (pair ⁻¹' {y | len (y - z) < ε}) ≠ 0) :
      z ∈ (positive : Set (Fin 2 → ℝ)) := by
    intro j _
    by_contra! h
    apply hz (1 / 2) (by norm_num)
    have hae : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
        x ∉ pair ⁻¹' {y | len (y - z) < 1 / 2} := by
      filter_upwards [hset.ae_bounds] with x hx hxball
      have hj : 1 ≤ pair x j := by
        fin_cases j
        · exact hx.1
        · exact hx.2.1
      have habs := abs_apply_le_len (pair x - z) j
      change len (pair x - z) < 1 / 2 at hxball
      change |pair x j - z j| ≤ len (pair x - z) at habs
      have hzj : z j ≤ 1 / 2 := le_of_not_gt h
      linarith [le_abs_self (pair x j - z j)]
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae
  have hpos (z : Fin 2 → ℝ) (hz : z ∈ (positive : Set (Fin 2 → ℝ))) :
      (1 / 2 : ℝ) < z 0 ∧ (1 / 2 : ℝ) < z 1 :=
    ⟨hz 0 (mem_univ _), hz 1 (mem_univ _)⟩
  have hF : ContDiffOn ℝ 1 F (positive : Set (Fin 2 → ℝ)) := by
    have hc (i : Fin 2) : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff
    exact (hc 0).contDiffOn.div ((hc 0).add (hc 1)).contDiffOn
      (fun z hz => by obtain ⟨h₀, h₁⟩ := hpos z hz; linarith)
  have hbound (z : Fin 2 → ℝ) (hz : z ∈ (positive : Set (Fin 2 → ℝ))) (d : Fin 2 → ℝ) :
      |fderiv ℝ F z d| ≤ (1 : ℝ) * len d := by
    obtain ⟨h₀, h₁⟩ := hpos z hz
    let a := z 0 / (z 0 + z 1)
    have hsum : 1 < z 0 + z 1 := by linarith
    have ha₀ : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have ha₁ : a ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    change |fderiv ℝ (fun y : Fin 2 → ℝ => y 0 / (y 0 + y 1)) z d| ≤ _
    rw [quotient_fderiv z d (by linarith)]
    change |((1 - a) * d 0 - a * d 1) / (z 0 + z 1)| ≤ _
    rw [abs_div, abs_of_pos (show 0 < z 0 + z 1 by linarith), one_mul]
    apply (div_le_iff₀ (show 0 < z 0 + z 1 by linarith)).2
    calc
      |(1 - a) * d 0 - a * d 1| ≤ |(1 - a) * d 0| + |a * d 1| := abs_sub _ _
      _ ≤ (1 - a) * len d + a * len d := by
        simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha₁), abs_of_nonneg ha₀]
        gcongr <;> exact abs_apply_le_len _ _
      _ = len d := by ring
      _ ≤ len d * (z 0 + z 1) := le_mul_of_one_le_right (len_nonneg _) hsum.le
  have hjet := contDiffOn_comp_locJet hs (by decide : 1 ≤ (2 : ℕ)) hjets positive
    (convex_pi (fun _ _ => convex_Ioi _)) hrange F hF 1 (by simpa using hbound)
  apply memSobolevLoc_congr hjet (fun _ _ => rfl)
  filter_upwards [hset.ae_bounds] with x hx
  have hsum : pair x 0 + pair x 1 ≠ 0 := by
    change U x + V x ≠ 0
    linarith [hx.1, hx.2.1]
  simp only [Fin.sum_univ_two, F, quotient_fderiv _ _ hsum, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  change (((1 - ratioT v₁ v₂ cStar x) * 1 - ratioT v₁ v₂ cStar x * 0) /
        ratioS v₁ v₂ cStar x) • H₁ x +
      (((1 - ratioT v₁ v₂ cStar x) * 0 - ratioT v₁ v₂ cStar x * 1) /
        ratioS v₁ v₂ cStar x) • H₂ x = _
  simp [ratioZ, ratioXi, ratioZeta, smul_smul, div_eq_mul_inv, mul_comm, sub_eq_add_neg]

end PLaplace.Paper

end
