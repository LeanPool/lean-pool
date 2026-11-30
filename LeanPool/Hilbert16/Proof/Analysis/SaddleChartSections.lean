/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Section intersections of a factorized saddle chart
Source: §2.4, lines 265–267; PROOF_ROUTE §2 item 4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Flow-transverse sections intersect the two coordinate branches smoothly.
Source: G09A9_SaddleChartSections, §2.4 lines 265–267.
Proof: compose the jointly smooth chart with the stable or unstable axis inclusion.
The chain rule identifies the branch derivative as DH applied to its coordinate
basis vector. Conjugacy expresses X on the branch as a scalar multiple of this
vector. Thus flow transversality gives curve transversality by linearity. Apply
transverseSeparatrixSections with domain V×(-radius,radius). Its product-domain
conclusion, evaluated at p0, puts each selected interval inside the chart interval.
Reorder the conclusions. No positivity, compactness or global orbit assertion is
used, and an empty family of sections is allowed.
-/
theorem saddleChartSections {m : ℕ}
    (V : Set (Fin m → ℝ)) (hV : IsOpen V) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ V)
    (radius : ℝ) (hradius : 0 < radius)
    (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (mu lam : (Fin m → ℝ) → ℝ) (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hconj : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      fderiv ℝ (H p) z (z.1 * (-mu p + f p z), z.2 * (lam p + g p z)) =
        X p (H p z)) :
    (∀ (n : ℕ) (stable : Fin n → Bool) (a₀ : Fin n → ℝ)
        (σ : Fin n → (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
        (W : Fin n → Set ((Fin m → ℝ) × (ℝ × ℝ))),
        let branch := fun i p a ↦ H p (if stable i then (a, 0) else (0, a))
        (∀ i, a₀ i ∈ Ioo (-radius) radius ∧ a₀ i ≠ 0) →
        (∀ i, IsOpen (W i) ∧ (p₀, branch i p₀ (a₀ i)) ∈ W i ∧
          ContDiffOn ℝ ∞ (fun q ↦ σ i q.1 q.2) (W i)) →
        (∀ i, σ i p₀ (branch i p₀ (a₀ i)) = 0 ∧
          fderiv ℝ (σ i p₀) (branch i p₀ (a₀ i)) (X p₀ (branch i p₀ (a₀ i))) ≠ 0) →
        ∃ (V' : Set (Fin m → ℝ)) (a : Fin n → (Fin m → ℝ) → ℝ),
          IsOpen V' ∧ p₀ ∈ V' ∧ V' ⊆ V ∧
          ∀ i, ContDiffOn ℝ ∞ (a i) V' ∧ a i p₀ = a₀ i ∧
            ContDiffOn ℝ ∞ (fun p ↦ branch i p (a i p)) V' ∧
            ∃ ε : ℝ, 0 < ε ∧
              Ioo (a₀ i - ε) (a₀ i + ε) ⊆ Ioo (-radius) radius ∧
              ∀ p ∈ V', a i p ∈ Ioo (a₀ i - ε) (a₀ i + ε) ∧
                ∀ b ∈ Ioo (a₀ i - ε) (a₀ i + ε), (p, branch i p b) ∈ W i ∧
                  (σ i p (branch i p b) = 0 ↔ b = a i p)) := by
  classical
  intro n stable a₀ σ W branch ha hW ht
  let I := Ioo (-radius) radius
  let B := I ×ˢ I
  let D : Fin n → Set ((Fin m → ℝ) × ℝ) := fun _ ↦ V ×ˢ I
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hradius⟩
  have hb : ∀ i, ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × ℝ ↦ branch i q.1 q.2) (D i) := by
    intro i
    cases hi : stable i
    · change ContDiffOn ℝ ∞
        (fun q : (Fin m → ℝ) × ℝ ↦ H q.1 (if stable i then (q.2, 0) else (0, q.2))) _
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      exact hH.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
        (fun q hq ↦ ⟨hq.1, h0, hq.2⟩)
    · change ContDiffOn ℝ ∞
        (fun q : (Fin m → ℝ) × ℝ ↦ H q.1 (if stable i then (q.2, 0) else (0, q.2))) _
      simp only [hi, ↓reduceIte]
      exact hH.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
        (fun q hq ↦ ⟨hq.1, hq.2, h0⟩)
  have htrans : ∀ i, fderiv ℝ (σ i p₀) (branch i p₀ (a₀ i))
      (deriv (branch i p₀) (a₀ i)) ≠ 0 := by
    intro i
    let z : ℝ × ℝ := if stable i then (a₀ i, 0) else (0, a₀ i)
    let v : ℝ × ℝ := if stable i then (1, 0) else (0, 1)
    let c : ℝ := if stable i then a₀ i * (-mu p₀ + f p₀ z)
      else a₀ i * (lam p₀ + g p₀ z)
    have hz : z ∈ B := by
      cases hi : stable i <;> simp only [z, hi, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨h0, (ha i).1⟩
      · exact ⟨(ha i).1, h0⟩
    have hHp : DifferentiableAt ℝ (H p₀) z :=
      ((hH.contDiffAt ((hV.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        ⟨hp₀, hz⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)
    have hd : HasDerivAt (fun a : ℝ ↦ if stable i then (a, 0) else (0, a)) v (a₀ i) := by
      cases hi : stable i <;> simp only [hi, v, Bool.false_eq_true, ↓reduceIte]
      · exact (hasDerivAt_const _ (0 : ℝ)).prodMk (hasDerivAt_id _)
      · exact (hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℝ))
    have hder : deriv (branch i p₀) (a₀ i) = fderiv ℝ (H p₀) z v :=
      (hHp.hasFDerivAt.comp_hasDerivAt (a₀ i) hd).deriv
    have hvec : (z.1 * (-mu p₀ + f p₀ z), z.2 * (lam p₀ + g p₀ z)) = c • v := by
      cases hi : stable i <;> simp [z, v, c, hi]
    apply curve_transverse_of_flow_transverse (branch i p₀) (σ i p₀) (a₀ i) c
      (X p₀ (branch i p₀ (a₀ i))) _ (ht i).2
    change X p₀ (H p₀ z) = c • deriv (branch i p₀) (a₀ i)
    rw [hder, ← map_smul, ← hvec]
    exact (hconj p₀ hp₀ z hz).symm
  obtain ⟨V', ε, a, hopen, hp, hsub, hrest⟩ := transverseSeparatrixSections
    V p₀ hV hp₀ branch σ a₀ D W
    (fun _ ↦ hV.prod isOpen_Ioo) (fun i ↦ (hW i).1) hb
    (fun i ↦ (hW i).2.2) (fun i ↦ ⟨hp₀, (ha i).1⟩)
    (fun i ↦ (hW i).2.1) (fun i ↦ (ht i).1) htrans
  refine ⟨V', a, hopen, hp, hsub, ?_⟩
  intro i
  rcases hrest i with ⟨hε, ha0, hasmooth, hhits, hamem, hpatch⟩
  refine ⟨hasmooth, ha0, hhits, ε i, hε, ?_, ?_⟩
  · intro b hb
    exact (hpatch p₀ hp b hb).1.2
  · intro p hp'
    exact ⟨hamem p hp', fun b hb ↦ (hpatch p hp' b hb).2⟩

end Hilbert16
