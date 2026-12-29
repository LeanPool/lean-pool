/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierJointSelector
public import LeanPool.BeurlingHelson.FourierMassDrop
public import LeanPool.BeurlingHelson.FourierMaskList

/-! # Appending a mask to a mask list -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierAppend
open scoped BigOperators
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates WeakVarianceCore
    WeakSelectionCore
open RelativeSelector RelativeMeasureEntropy StrongEntropySelector FourierJointSelector
    FourierMassDrop
open FourierHitCover
open FourierMaskList FourierSmoothSelfCharge FourierAdaptiveCompression FourierMeasureSelfCharge
    FourierActualM10 FourierStrongComposition

variable {τ H : Type*} [Fintype τ] [DecidableEq τ] [Fintype H] [DecidableEq H] [Nonempty H]
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem singleton_primitive_relative_zero (w : ℝ → ℝ) (M : ℝ) :
    relWeakComplex ν (fun _ : Unit=>1) (fun _ : Unit=>w) M 0 := by
  intro h hm hb he
  have hz (x : ℝ) : vdev (fun _ : Unit=>1) (fun _ : Unit=>w) () x=0 := by
    unfold vdev rmean weightedMaskMean dev
    simp
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul]
  have heq : (fun x=>h x*(vdev (fun _ : Unit=>1) (fun _ : Unit=>w) () x:ℂ))=fun _=>0 := by
    funext x
    rw [hz,Complex.ofReal_zero,mul_zero]
  rw [heq]
  simp

omit [DecidableEq τ] in
theorem append_mask_properties (p : τ → ℝ) (s : τ → ℝ) (M c : ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hStrong : strongWeak ν p (fun t => χ (s t)) M ((c / M) ^ 2)) :
    let w := fun x=>‖witnessMean p s x‖^2
    Continuous w ∧ (∀ x,0≤w x ∧ w x≤1) ∧ w 0=1 ∧
      rootNovelty ν (fun xy=>smoothResidual (m8delta M) (w xy.1) (w xy.2) (w (xy.1-xy.2)))
        (fun x=>Real.sqrt (w x))<1/10000 := by
  let q := fun _ : Unit=>p
  let t := fun _ : Unit=>s
  let P := fun _ : Unit=>(1:ℝ)
  let w := fun x=>‖witnessMean p s x‖^2
  have hP : ∀ i,0≤P i := by intro i; norm_num [P]
  have hP1 : ∑ i,P i=1 := by simp [P]
  have hq : ∀ i j,0≤q i j := fun _=>hp
  have hq1 : ∀ i,∑ j,q i j=1 := fun _=>hp1
  have hr := singleton_primitive_relative_zero ν w M
  have hRel : relWeakComplex ν P (fun i x=>‖witnessMean (q i) (t i) x‖^2) M ((c^2/M^3)*0) := by
    rw [mul_zero]
    exact hr
  have H := adaptive_smooth_mask_invariant ν P q t M c 0 hM hν hc hc1
    (by norm_num) (by linarith) hP hP1 hq hq1 (fun _=>hStrong) hRel
  have he : primitiveMask P q t=w := by
    funext x
    simp [primitiveMask,RelativeMeasureEntropy.rmean,weightedMaskMean,P,q,t,w]
  dsimp only at H
  rw [he] at H
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.2.2.2.2.2⟩

omit [DecidableEq H] in
theorem actual_level_zero_append (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c γ η : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (L : List MaskRow) (hL : MaskListGood ν base M γ η L)
    (K : Fin L.length → H → ℝ × ℝ → ℝ) (hKm : ∀ i k, Measurable (K i k))
    (hKR : ∀ i k xy, |K i k xy| ≤ rowResidual M (L.get i) xy)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (hfail : ∀ t ∈ S, ∀ i, ∃ k : H, 1 / 100 ≤ ‖pairTest ν θ (s t) (K i k)‖)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * Real.pi < phaseDefect q (s i - s j))
    (hSize : (20 : ℝ) ≤ (S.card : ℝ) * Real.exp
        (-(jointC M (c / M) + jointD M (8 * (Fintype.card H : ℝ))) * M)) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧ 20≤T.card ∧
      strongWeak ν (uniformOn T) (fun t=>χ (s t)) M ((c/M)^2) ∧
      let e : MaskRow := ⟨0,fun y=>‖witnessMean (uniformOn T) s y‖^2⟩
      MaskListGood ν base M γ η (L++[e]) ∧
      strongWeak ν (joint (uniformOn T) (fun _=>uniformOn T))
        (fun ij : τ×τ=>χ (s ij.2-s ij.1)) M (((c/M)^2)+((c/M)^2)) := by
  classical
  let α := c/M
  have hM0 : 0<M := by linarith
  have hα : 0<α := div_pos hc hM0
  have herror : M*α≤1/1000 := by
    dsimp [α]
    rw [show M*(c/M)=c by field_simp]
    linarith only [hc1]
  let R := fun i : Fin L.length=>rowResidual M (L.get i)
  have hRp (i : Fin L.length) : Continuous (R i) ∧ (∀ xy,0≤R i xy ∧ R i xy≤1) := by
    have hg := hL.each _ (List.get_mem L i)
    exact maskResidual_properties M _ hM0 hg.cont hg.bounds
  obtain ⟨T,hT,hsub,hStrong,hNovel,hfrac⟩ :=
    actual_joint_hit_selector ν θ 0 K R s S hS M α hM hα hν hθm hθ hKm
      (fun i=>(hRp i).1.measurable) (fun i xy=>((hRp i).2 xy).1) (fun i xy=>((hRp i).2 xy).2)
      hKR (fun t ht i=>by simpa using hfail t ht i) herror
  have hS0 : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
  have hT20' : (20:ℝ)≤T.card := by
    have H := (le_div_iff₀ hS0).1 hfrac
    rw [mul_comm] at H
    exact hSize.trans H
  have hT20 : 20≤T.card := by exact_mod_cast hT20'
  let e : MaskRow := ⟨0,fun y=>‖witnessMean (uniformOn T) s y‖^2⟩
  have hProps := append_mask_properties ν (uniformOn T) s M c hM hν hc.le hc1
    (uniformOn_nonneg _) (uniformOn_sum _ hT) hStrong
  change Continuous e.mask ∧ (∀ y,0≤e.mask y ∧ e.mask y≤1) ∧ e.mask 0=1 ∧ rowNovelty ν M e
      e<1/10000 at hProps
  obtain ⟨heC,heB,he0,heSelf⟩ := hProps
  have hDrop := actual_uniform_separated_mask_drop ν θ base q T s hT20 hθm hθ hBaseM hBase
    hsup hq harg hgood (fun i hi j hj hij=>hsep i (hsub hi) j (hsub hj) hij)
  change 1/20≤massDrop ν base e.mask at hDrop
  have hpot : (e.level:ℝ)*η≤rootPotential ν e.mask := by
    rw [show e.level = 0 from rfl, Nat.cast_zero, zero_mul]
    exact integral_nonneg (fun _=>Real.sqrt_nonneg _)
  have hCap : e.level≤⌊M/η⌋₊ := Nat.zero_le _
  have heGood : MaskGood ν base M γ η e :=
    ⟨heC,heB,he0,hpot,heSelf.le,hγ.trans hDrop,hCap⟩
  have hOld (a : MaskRow) (ha : a∈L) : 1/1000≤rowNovelty ν M a e := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    have H := hNovel i
    unfold rowNovelty
    rw [←hi]
    change 1/1000≤rootNovelty ν (rowResidual M (L.get i))
        (fun x=>Real.sqrt (‖witnessMean (uniformOn T) s x‖^2))
    simp_rw [Real.sqrt_sq (norm_nonneg _)]
    exact H
  have hNew := maskList_append_zero ν base M γ η L e hL heGood rfl hOld
  have hRaw := strong_square_witness ν (uniformOn T) s M (α^2)
    (uniformOn_nonneg _) (uniformOn_sum _ hT) hStrong
  exact ⟨T,hT,hsub,hT20,hStrong,hNew,hRaw⟩

end FourierAppend


end
end FourierBank
