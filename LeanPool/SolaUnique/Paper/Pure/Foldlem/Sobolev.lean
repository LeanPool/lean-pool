/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms

/-! # Foldlem: Sobolev -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem inv_last_nonneg {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) {x : Fin (k + 1) → ℝ}
    (ht : x ∈ Ψ.target) (hx : x ∈ closure (Ω : Set (Fin (k + 1) → ℝ))) :
    0 ≤ Ψ.symm x (Fin.last k) := by
  by_contra! h
  have hm := Ψ.map_target ht
  rw [hΨ.1] at hm
  have hbad : x ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [← hΨ.2.2.2.2]
    exact ⟨Ψ.symm x, ⟨hm, h⟩, Ψ.right_inv ht⟩
  exact hbad.2 hx

private theorem fold_restrict_chart {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {D H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hD : (D : Set (Fin (k + 1) → ℝ)) = O ∩ (Ω : Set (Fin (k + 1) → ℝ)))
    (hH : (H : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    {L₁ L₂ : NNReal} (hLip : LipPair Ψ L₁ L₂) :
    ∃ T : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      (⟨T.source, T.open_source⟩ : TopologicalSpace.Opens _) = H ⊓ upperHalfSpace k ∧
      (⟨T.target, T.open_target⟩ : TopologicalSpace.Opens _) = D ∧ (⇑T) = Ψ ∧ LipPair T L₁ L₂ := by
  have hsource {y : Fin (k + 1) → ℝ} (hy : y ∈ (H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _)) : y ∈ Ψ.symm '' O := by
    obtain ⟨hy, hpos⟩ := X4_mem_Hp.mp hy
    rw [hH] at hy
    rcases hy with hy | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact hy
    · rw [X4_reflectLast_last] at hpos
      linarith [inv_last_nonneg hO.1 (hO.2.1 hx).1 (hO.2.1 hx).2]
  have hs : (↑(H ⊓ upperHalfSpace k) : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsource hy
    exact Ψ.map_target (hO.2.1 hx).1
  have ht : (D : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.target := by
    rw [hD]
    exact fun _ hx => (hO.2.1 hx.1).1
  have hf : Set.MapsTo Ψ (↑(H ⊓ upperHalfSpace k)) (D : Set (Fin (k + 1) → ℝ)) := by
    intro y hy
    have hpos := (X4_mem_Hp.mp hy).2
    have hys := hs hy
    rw [hO.1.1] at hys
    have hyΩ : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hO.1.2.2.1]
      exact ⟨y, ⟨hys, hpos⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := hsource hy
    rw [hD]
    refine ⟨?_, hyΩ.2⟩
    rwa [← he, Ψ.right_inv (hO.2.1 hx).1]
  have hg : Set.MapsTo Ψ.symm (D : Set (Fin (k + 1) → ℝ)) (↑(H ⊓ upperHalfSpace k)) := by
    intro x hx
    have hxt := ht hx
    rw [hD] at hx
    refine X4_mem_Hp.mpr ⟨?_, ?_⟩
    · rw [hH]
      exact Or.inl (Set.mem_image_of_mem _ hx.1)
    · have h : x ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := ⟨hxt, hx.2⟩
      rw [← hO.1.2.2.1] at h
      obtain ⟨y, hy, rfl⟩ := h
      rw [← hO.1.1] at hy
      rw [Ψ.left_inv hy.1]
      exact hy.2
  let T : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ) :=
    { toFun := Ψ, invFun := Ψ.symm
      source := ↑(H ⊓ upperHalfSpace k), target := D
      map_source' := hf, map_target' := hg
      left_inv' := fun _ hy => Ψ.left_inv (hs hy)
      right_inv' := fun _ hx => Ψ.right_inv (ht hx)
      continuousOn_toFun := Ψ.continuousOn.mono hs
      continuousOn_invFun := Ψ.continuousOn_symm.mono ht
      open_source := (H ⊓ upperHalfSpace k).isOpen
      open_target := D.isOpen }
  exact ⟨T, rfl, rfl, rfl,
    fun x hx y hy => hLip.1 x (hs hx) y (hs hy),
    fun x hx y hy => hLip.2 x (ht hx) y (ht hy)⟩

private theorem unweighted_sobolev_norm {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {r : ℝ} [Fact (1 ≤ r)] (v : SobolevSpace D r) :
    eLpNorm v.value (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) +
      eLpNorm (fun x => WithLp.ofLp (v.grad x)) (ENNReal.ofReal r)
        (volume.restrict (D : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (2 * ‖v‖) := by
  have hv : ‖v.value‖ ≤ ‖v‖ := sobolev_norm_value_le v
  have hg : ‖v.grad‖ ≤ ‖v‖ := WithLp.norm_snd_le (x := v.val)
  have hm := (memSobolev_of_sobolevSpace v).2.1.aestronglyMeasurable
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => WithLp.ofLp (v.grad x)) (g := ⇑v.grad) (c := (1 : ℝ)) hm
    (Eventually.of_forall fun x => by
      rw [one_mul]
      calc
        ‖WithLp.ofLp (v.grad x)‖ ≤ len (WithLp.ofLp (v.grad x)) := PLaplace.norm_le_len _
        _ = ‖v.grad x‖ := by rw [← PLaplace.norm_toLp_eq_len, WithLp.toLp_ofLp])
    (ENNReal.ofReal r)
  calc
    _ ≤ ‖v.value‖ₑ + ‖v.grad‖ₑ := by
      rw [Lp.eNorm_def, Lp.eNorm_def]
      exact add_le_add le_rfl (by simpa using he)
    _ = ENNReal.ofReal (‖v.value‖ + ‖v.grad‖) := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ ENNReal.ofReal (2 * ‖v‖) := ENNReal.ofReal_le_ofReal (by linarith)

private theorem sobolev_norm_le_unweighted {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {r : ℝ} [Fact (1 ≤ r)] (v : SobolevSpace D r) :
    ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (max 1 (n : ℝ)) *
      (eLpNorm v.value (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) +
      eLpNorm (fun x => WithLp.ofLp (v.grad x)) (ENNReal.ofReal r)
        (volume.restrict (D : Set (Fin n → ℝ)))) := by
  have hg := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := ⇑v.grad) (g := fun x => WithLp.ofLp (v.grad x)) (c := (n : ℝ))
    (Lp.aestronglyMeasurable v.grad)
    (Eventually.of_forall fun x => by
      rw [← WithLp.toLp_ofLp 2 (v.grad x), PLaplace.norm_toLp_eq_len]
      exact PLaplace.len_le _)
    (ENNReal.ofReal r)
  calc
    ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (‖v.value‖ + ‖v.grad‖) :=
      ENNReal.ofReal_le_ofReal (sobolev_norm_le_add v)
    _ = ‖v.value‖ₑ + ‖v.grad‖ₑ := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ _ := by
      rw [mul_add, Lp.eNorm_def, Lp.eNorm_def]
      apply add_le_add
      · exact le_mul_of_one_le_left' (by exact_mod_cast ENNReal.ofReal_le_ofReal (le_max_left 1
          (n : ℝ)))
      · exact hg.trans (by gcongr; exact le_max_right 1 _)

/-- `foldlem#sobolev`: the pullback and even reflection preserve
Sobolev membership, with a norm bound uniform at fixed bi-Lipschitz constants and the two gradient
formulas. The fold
commutes with Lipschitz compositions and products on the folded patch. -/
theorem foldlem.sobolev {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) :
    let upper : Set (Fin (k + 1) → ℝ) := {y | 0 < y (Fin.last k)}
    (∀ (r : ℝ) (hr : 1 ≤ r) (L₁ L₂ : NNReal), ∃ c : ℝ, 0 < c ∧
      ∀ (Ω' : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
        (Ψ' : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
        (O' : Set (Fin (k + 1) → ℝ)) (hO' : IsFoldPatch Ω' Ψ' O'), LipPair Ψ' L₁ L₂ →
      ∀
        (OΩ' OΨ' : TopologicalSpace.Opens (Fin (k + 1) → ℝ)),
        (OΩ' : Set (Fin (k + 1) → ℝ)) = O' ∩ (Ω' : Set (Fin (k + 1) → ℝ)) →
        (OΨ' : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω' Ψ' O' hO' →
      ∀ (w : (Fin (k + 1) → ℝ) → ℝ) (Dw : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
        MemSobolev OΩ' r hr w Dw →
        ∃ DwΨ' : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          MemSobolev OΨ' r hr (foldFunction Ω' Ψ' O' hO' w) DwΨ' ∧
          eLpNorm (foldFunction Ω' Ψ' O' hO' w) (ENNReal.ofReal r)
              (volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ))) +
            eLpNorm DwΨ' (ENNReal.ofReal r) (volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ))) ≤
            ENNReal.ofReal c *
              (eLpNorm w (ENNReal.ofReal r) (volume.restrict (OΩ' : Set (Fin (k + 1) → ℝ))) +
                eLpNorm Dw (ENNReal.ofReal r) (volume.restrict (OΩ' : Set (Fin (k + 1) → ℝ)))) ∧
          (∀ᵐ y ∂volume.restrict ((OΨ' : Set (Fin (k + 1) → ℝ)) ∩ upper),
            DwΨ' y = (chartJacobian Ψ' y).transpose.mulVec (Dw (Ψ' y))) ∧
          ∀ᵐ y ∂volume.restrict (OΨ' : Set (Fin (k + 1) → ℝ)),
            DwΨ' (reflectLast y) = reflectLast (DwΨ' y)) ∧
    (∀ (F : ℝ → ℝ) (K : NNReal), LipschitzWith K F → ∀ (w : (Fin (k + 1) → ℝ) → ℝ),
      ∀ y ∈ foldedPatch Ω Ψ O hO, foldFunction Ω Ψ O hO (F ∘ w) y = F (foldFunction Ω Ψ O hO w y)) ∧
    (∀ (w v : (Fin (k + 1) → ℝ) → ℝ), ∀ y ∈ foldedPatch Ω Ψ O hO,
      foldFunction Ω Ψ O hO (fun x => w x * v x) y =
        foldFunction Ω Ψ O hO w y * foldFunction Ω Ψ O hO v y) := by
  intro upper
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro r hr L₁ L₂
    let : Fact (1 ≤ r) := ⟨hr⟩
    obtain ⟨C, hC, hB⟩ := exists_pullbackEquiv (n := k + 1) r L₁ L₂
    let D₀ : ℝ := (2 : ℝ) ^ (1 / r)
    refine ⟨2 * (D₀ * C) * max 1 ((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
    intro Ω Ψ O' hO' hL D H hD hH w Dw hw
    obtain ⟨T, hTs, hTt, hTe, hTL⟩ := fold_restrict_chart hO' hD hH hL
    obtain ⟨B, hBae, _, hBn, _⟩ := hB T hTL
    let P := H ⊓ upperHalfSpace k
    have hTs' : T.source = (P : Set (Fin (k + 1) → ℝ)) := congrArg
        TopologicalSpace.Opens.carrier hTs
    have hTt' : T.target = (D : Set (Fin (k + 1) → ℝ)) := congrArg
        TopologicalSpace.Opens.carrier hTt
    have hv : MemSobolev (⟨T.target, T.open_target⟩ : TopologicalSpace.Opens _) r hr w Dw :=
      hTt.symm ▸ hw
    obtain ⟨v, hval, hgrad⟩ := exists_sobolev_of_memSobolev hr hv
    have hcast : ∀ (T₀ P₀ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) (e : T₀ = P₀)
        (a : SobolevSpace T₀ r),
        (⇑(e ▸ a : SobolevSpace P₀ r).value : (Fin (k + 1) → ℝ) → ℝ) = a.value ∧
        ((fun y => WithLp.ofLp ((e ▸ a : SobolevSpace P₀ r).grad y)) =
          fun y => WithLp.ofLp (a.grad y)) ∧ ‖(e ▸ a : SobolevSpace P₀ r)‖ = ‖a‖ := by
      intros T₀ P₀ e a
      cases e
      exact ⟨rfl, rfl, rfl⟩
    let u : SobolevSpace P r := Eq.rec (motive := fun Q _ => SobolevSpace Q r) (B v) hTs
    obtain ⟨hcv, hcg, hcn⟩ := hcast _ _ hTs (B v)
    have hun : ‖u‖ ≤ C * ‖v‖ := hcn.le.trans (hBn v)
    have huAE : (B v).value =ᵐ[volume.restrict T.source] (fun y => w (Ψ y)) := by
      refine (hBae v).1.trans ?_
      filter_upwards [X3_ae_comp hTL hval] with y hy
      rw [← hTe]
      exact hy
    have huG : (fun y => WithLp.ofLp ((B v).grad y)) =ᵐ[volume.restrict T.source]
        (fun y => (chartJacobian Ψ y).transpose.mulVec (Dw (Ψ y))) := by
      refine (hBae v).2.trans ?_
      filter_upwards [X3_ae_comp hTL hgrad] with y hy
      unfold chartJacobian
      rw [← hTe, hy]
    have huAE' : u.value =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))]
        (fun y => w (Ψ y)) := by
      rw [show ⇑u.value = ⇑(B v).value from hcv, ← hTs']
      exact huAE
    have huG' : (fun y => WithLp.ofLp (u.grad y)) =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))]
        (fun y => (chartJacobian Ψ y).transpose.mulVec (Dw (Ψ y))) := by
      rw [show (fun y => WithLp.ofLp (u.grad y)) = _ from hcg, ← hTs']
      exact huG
    have hsym : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H := by
      ext y
      change reflectLast y ∈ (H : Set (Fin (k + 1) → ℝ)) ↔ y ∈ (H : Set (Fin (k + 1) → ℝ))
      rw [hH]
      have hR : ∀ {z}, z ∈ foldedPatch Ω Ψ O' hO' →
          reflectLast z ∈ foldedPatch Ω Ψ O' hO' := fun {z} hz =>
        foldedPatch_reflect Ω Ψ O' hO' ▸ Set.mem_image_of_mem reflectLast hz
      exact ⟨fun hy => X4_reflectLast_reflectLast y ▸ hR hy, hR⟩
    obtain ⟨S, hS⟩ := exists_evenReflection r H hsym
    obtain ⟨hSv, hSg, hSgR, hSn⟩ := hS u
    let a := S u
    let G : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun y => WithLp.ofLp (a.grad y)
    have hSv' := (X4_ae_split H hsym).mp hSv
    have hvalFold : a.value =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))]
        foldFunction Ω Ψ O' hO' w := by
      refine (X4_ae_split H hsym).mpr ⟨?_, ?_⟩
      · filter_upwards [hSv'.1, huAE', ae_restrict_mem (X4_measurableSet_Hp H)] with y h1 h2 hy
        obtain ⟨hy, hpos⟩ := X4_mem_Hp.mp hy
        rw [hH] at hy
        simpa only [ite_eq_left hpos, foldFunction, ite_eq_left hy, ite_eq_left hpos.le, h2]
            using h1
      · filter_upwards [hSv'.2, huAE', ae_restrict_mem (X4_measurableSet_Hp H)] with y h1 h2 hy
        obtain ⟨hy, hpos⟩ := X4_mem_Hp.mp hy
        have hRy : reflectLast y ∈ (H : Set (Fin (k + 1) → ℝ)) := by
          change y ∈ reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ))
          rwa [hsym]
        rw [hH] at hRy
        have hneg : reflectLast y (Fin.last k) < 0 := by
          simpa only [X4_reflectLast_last] using neg_neg_of_pos hpos
        simpa only [ite_eq_right hneg.not_gt, ite_eq_left hneg, foldFunction, ite_eq_left hRy,
          ite_eq_right hneg.not_ge, X4_reflectLast_reflectLast, h2] using h1
    have ha := memSobolev_of_sobolevSpace a
    refine ⟨G, ⟨ha.1.ae_eq hvalFold, ha.2.1, hasWeakGradient_congr_ae ha.2.2 hvalFold
      (EventuallyEq.rfl)⟩, ?_, ?_, ?_⟩
    · rw [← eLpNorm_congr_ae hvalFold, ← hTt']
      change (⇑v.value : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[volume.restrict T.target] w at hval
      change (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict T.target] Dw at hgrad
      rw [← eLpNorm_congr_ae hval, ← eLpNorm_congr_ae hgrad]
      have hnorm : ‖a‖ ≤ (D₀ * C) * ‖v‖ := by
        change ‖S u‖ ≤ _
        rw [hSn, mul_assoc]
        exact mul_le_mul_of_nonneg_left hun (by positivity)
      calc
        _ ≤ ENNReal.ofReal (2 * ‖a‖) := unweighted_sobolev_norm a
        _ ≤ ENNReal.ofReal (2 * (D₀ * C) * ‖v‖) := ENNReal.ofReal_le_ofReal (by
          rw [mul_assoc]
          gcongr)
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (D₀ * C)),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (D₀ * C)), mul_assoc]
          gcongr
          exact sobolev_norm_le_unweighted v
    · change ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
        G y = (chartJacobian Ψ y).transpose.mulVec (Dw (Ψ y))
      filter_upwards [hSg, huG'] with y h1 h2
      exact (congrArg WithLp.ofLp h1).trans h2
    · apply (X4_ae_split H hsym).mpr
      have hreflect : ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
          G (reflectLast y) = reflectLast (G y) := by
        filter_upwards [hSg, hSgR] with y h1 h2
        exact h2.trans (congrArg (fun z => reflectLast (WithLp.ofLp z)) h1.symm)
      refine ⟨hreflect, hreflect.mono fun y hy => ?_⟩
      rw [X4_reflectLast_reflectLast, hy, X4_reflectLast_reflectLast]
  · intro F _ _ w y hy
    simp only [foldFunction, ite_eq_left hy]
    split_ifs <;> rfl
  · intro w v y hy
    simp only [foldFunction, ite_eq_left hy]
    split_ifs <;> rfl

end PLaplace.Paper

end
