/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcSysB

/-! # Arcs and rays, part G

Part of the proof in `MLC/ArcSys.lean` (see the table there): the data of `Rays` for the tree.
`un_exists_hol` has the hypotheses of `KahnTreeB.un_exists`: `Annul.ExtRiemann` and
`KahnTreeB.CaraExt`, both ACCEPTED (references at their definitions).
-/

public section

section Uniformization
open Set Filter Topology Metric
open MLC.Thurston (z)

namespace MLC.ArcSys
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom)
open MLC.KahnTreeB (Un)

/-! ## 10. The uniformization of the complement of the tree is holomorphic -/

end MLC.ArcSys
end Uniformization

section Final
open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.ArcSys
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)
open MLC.KahnTreeB

/-! ## 11. The size of the corners -/

/-- finitely many rays have corners of a common size -/
lemma exists_kappa {T D N O : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ) (hDT : D ⊆ T) {Θ : Set ℝ}
    (per : ∀ θ ∈ Θ, ∀ n : ℤ, θ + n * (2 * Real.pi) ∈ Θ)
    (fin : (Θ ∩ Icc 0 (2 * Real.pi)).Finite) (foot : ∀ θ ∈ Θ, Ψ (pt 0 θ) ∈ D)
    (hO : IsOpen O) (hDO : D ⊆ O) (hON : O \ D ⊆ N) :
    ∃ κ,
      0 < κ ∧
        κ < Real.pi ∧
          (∀ θ ∈ Θ, ∀ θ' ∈ Θ, |θ - θ'| ≤ κ → θ = θ') ∧
            ∀ θ ∈ Θ, ∀ x ∈ Ioc 0 κ, ∀ η, |η - θ| ≤ κ → Ψ (pt x η) ∈ N \ D :=
  by
  have hπ := Real.pi_pos
  have fin' : (Θ ∩ Icc (-Real.pi) (3 * Real.pi)).Finite :=
    by
    refine
      ((fin.image fun θ => θ - 2 * Real.pi).union
            (fin.union (fin.image fun θ => θ + 2 * Real.pi))).subset
        ?_
    rintro θ ⟨h1, h2, h3⟩
    have p1 := per θ h1 1; have p2 := per θ h1 (-1)
    push_cast at p1 p2
    rcases lt_or_ge θ 0 with h | h
    · exact Or.inl ⟨θ + 2 * Real.pi, ⟨by simpa using p1, by linarith, by linarith⟩, by ring⟩
    rcases le_or_gt θ (2 * Real.pi) with h' | h'
    · exact Or.inr (Or.inl ⟨h1, h, h'⟩)
    · exact
        Or.inr
          (Or.inr
            ⟨θ - 2 * Real.pi,
              ⟨by simpa [sub_eq_add_neg] using p2, by linarith, by linarith⟩, by ring⟩)
  have one :
    ∀ θ ∈ Θ ∩ Icc 0 (2 * Real.pi),
      ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        (∀ θ' ∈ Θ, |θ - θ'| ≤ κ → θ = θ') ∧
          ∀ x ∈ Ioc 0 κ, ∀ η, |η - θ| ≤ κ → Ψ (pt x η) ∈ N \ D :=
    fun θ hθ =>
    by
    obtain ⟨ε, e1, e2⟩ :=
      Metric.isOpen_iff.1
        (fin'.subset sdiff_subset :
            ((Θ ∩ Icc (-Real.pi) (3 * Real.pi)) \ { θ }).Finite).isClosed.isOpen_compl
        θ fun h => h.2 rfl
    have h1 : ContinuousWithinAt Ψ {ζ | 0 ≤ ζ.re} (pt 0 θ) := X.cont _ (le_refl (0 : ℝ))
    obtain ⟨δ, d1, d2⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (hO.mem_nhds (hDO (foot θ hθ.1))))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min e1 (half_pos d1)) hπ)] with κ hκ
    have k1 := hκ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have k2 := hκ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have k3 := hκ.2.trans_le (min_le_right _ _)
    refine ⟨fun θ' hθ' h => ?_, fun x hx η hη => ?_⟩
    · by_contra hne
      have h' := abs_le.1 h
      refine
        e2 (show θ' ∈ ball θ ε by rw [mem_ball, Real.dist_eq, abs_sub_comm]; linarith)
          ⟨⟨hθ', by linarith [hθ.2.1], by linarith [hθ.2.2]⟩, fun h => hne h.symm⟩
    · have m : pt x η ∈ ball (pt 0 θ) δ ∩ {ζ | 0 ≤ ζ.re} :=
        by
        refine ⟨?_, hx.1.le⟩
        rw [mem_ball, dist_eq_norm]
        have h2 := Complex.norm_le_abs_re_add_abs_im (pt x η - pt 0 θ)
        have h3 : (pt x η - pt 0 θ).re = x := by simp [pt]
        have h4 : (pt x η - pt 0 θ).im = η - θ := by simp [pt]
        rw [h3, h4, abs_of_pos hx.1] at h2; linarith [hx.2]
      have hD : Ψ (pt x η) ∉ D := fun h => X.out _ (show 0 < (pt x η).re from hx.1) (hDT h)
      exact ⟨hON ⟨d2 m, hD⟩, hD⟩
  obtain ⟨κ, h1, h2, h3⟩ :=
    (((Filter.eventually_all_finite fin).2 one).and (Ioo_mem_nhdsGT hπ)).exists
  refine ⟨κ, h2, h3, fun θ hθ θ' hθ' h => ?_, fun θ hθ x hx η hη => ?_⟩ <;>
    obtain ⟨n, n1, n2⟩ := shift_ex (2 * Real.pi) θ
  · have :=
      (h1 _ ⟨per θ hθ n, by linarith, n1⟩).1 _ (per θ' hθ' n)
        (by rwa [add_sub_add_right_eq_sub])
    linarith
  · have :=
      (h1 _ ⟨per θ hθ n, by linarith, n1⟩).2 x hx (η + n * (2 * Real.pi))
        (by rwa [add_sub_add_right_eq_sub])
    rwa [X.per'] at this

/-- a point of the collar can be joined to a corner -/
lemma foot_path {ι : Type} [Finite ι] {Dᵢ : ι → Set ℂ} {g : ι → ℂ ≃ₜ ℂ} (Δ : Disks Dᵢ g)
    {C : Type*} [TopologicalSpace C] {N : Set ℂ} {e : C × ℝ → ℂ} {ϑ : ℂ → C} {r : ℂ → ℝ}
    (Z : Collar (⋃ i, Dᵢ i) N e ϑ r) {T : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ) {Θ : Set ℝ} (foot : ∀ i,
        ∃ θ ∈ Θ, Ψ (pt 0 θ) ∈ Dᵢ i) {κ : ℝ} (hκ : 0 < κ)
    (near : ∀ θ ∈ Θ, ∀ x ∈ Ioc 0 κ, ∀ η, |η - θ| ≤ κ → Ψ (pt x η) ∈ N \ ⋃ i, Dᵢ i)
        : ∀ w ∈ N \ ⋃ i, Dᵢ i, ∃ θ ∈ Θ, JoinedIn (N \ ⋃ i, Dᵢ i) w (Ψ (pt κ θ)) := fun w hw => by
  obtain ⟨O, o1, o2, o3⟩ := Z.nhd 1 one_pos
  obtain ⟨δ₁, d1, d1'⟩ := Δ.thin_all o1 o2
  obtain ⟨δ₂, d2, d2'⟩ := Δ.width
  set δ := min δ₁ δ₂ with hδ
  have dp : 0 < δ := lt_min d1 d2
  let U : ι → Set ℂ := fun i => (g i).symm ⁻¹' ball 0 (1 + δ)
  have Uo : ∀ i, IsOpen (U i) := fun i => isOpen_ball.preimage (g i).symm.continuous
  have DU : ∀ i, Dᵢ i ⊆ U i := fun i x hx => by
    have := (Δ.mem_iff).1 hx
    simp only [U, mem_preimage, mem_ball_zero_iff]; linarith
  -- the annulus around a disk
  have ann : ∀ i, IsPathConnected (g i '' {z | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ}) := fun i => by
    have ho : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ} := by
      have h1 : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have h2 : IsOpen {z : ℂ | ‖z‖ < 1 + δ} := isOpen_lt continuous_norm continuous_const
      exact h1.inter h2
    have hc : IsConnected {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ} := ⟨⟨((1 + δ / 2 : ℝ) : ℂ), by
      change 1 < ‖((1 + δ / 2 : ℝ) : ℂ)‖ ∧ ‖((1 + δ / 2 : ℝ) : ℂ)‖ < 1 + δ
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; constructor <;> linarith⟩,
          ring_conn (1 + δ)⟩
    exact (ho.isConnected_iff_isPathConnected.1 hc).image (g i).continuous
  have annN : ∀ i, g i '' {z | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ} ⊆ N \ ⋃ i, Dᵢ i := fun i => by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    have h3 : ‖(g i).symm (g i z)‖ ≤ 1 + δ := by rw [Homeomorph.symm_apply_apply]; exact h2.le
    have h4 : g i z ∉ ⋃ i, Dᵢ i := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have h5 := (Δ.mem_iff).1 hj
      have h6 := d2' i j (g i z) (h3.trans (by linarith [min_le_right δ₁ δ₂])) (by linarith)
      subst h6; rw [Homeomorph.symm_apply_apply] at h5; linarith
    exact ⟨(o3 _ ⟨d1' i _ (h3.trans (by linarith [min_le_left δ₁ δ₂])), h4⟩).1, h4⟩
  have inA : ∀ i, ∀ v ∈ U i, v ∉ (⋃ i, Dᵢ i) → v ∈ g i '' {z | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ} :=
      fun i v hv hD => by
    refine ⟨(g i).symm v, ⟨?_, mem_ball_zero_iff.1 hv⟩, (g i).apply_symm_apply v⟩
    by_contra! h; exact hD (mem_iUnion.2 ⟨i, Δ.mem_iff.2 h⟩)
  -- down the collar
  obtain ⟨ε, e1, e2⟩ := Z.e_small (⋃ i, U i) (isOpen_iUnion Uo) (iUnion_mono DU)
  have rw' := Z.r_pos w hw
  set ρ := min (ε / 2) (r w) with hρ
  have ρ0 : 0 < ρ := lt_min (half_pos e1) rw'.1
  have ρ1 : ρ ≤ 1 := (min_le_right _ _).trans rw'.2
  have J1 : JoinedIn (N \ ⋃ i, Dᵢ i) w (e (ϑ w, ρ)) := by
    have hu : uIcc (r w) ρ ⊆ Ioc 0 1 := fun t ht => by
      rw [uIcc_of_ge (min_le_right _ _)] at ht; exact ⟨ρ0.trans_le ht.1, ht.2.trans rw'.2⟩
    have := joined_of (S := N \ ⋃ i, Dᵢ i) (f := fun t => e (ϑ w, t)) (a := r w) (b := ρ)
        (Z.e_cont.comp (by fun_prop) fun t ht => ⟨trivial, Ioc_subset_Icc_self (hu ht)⟩)
        fun t ht => Z.e_pos _ _ (hu ht)
    rwa [Z.right w ⟨hw.1, fun h => hw.2 (interior_subset h)⟩] at this
  obtain ⟨i, hi⟩ := mem_iUnion.1 (e2 (ϑ w) ρ ⟨ρ0, ρ1⟩ (by linarith [min_le_left (ε / 2) (r w)]))
  have m1 := inA i _ hi (Z.e_pos (ϑ w) ρ ⟨ρ0, ρ1⟩).2
  obtain ⟨θ, hθ, hf⟩ := foot i
  -- a point of the ray in the annulus
  have h1 : ContinuousOn (fun x : ℝ => Ψ (pt x θ)) (Ici 0) := X.cont.comp (pt_cont.comp (by
      fun_prop : Continuous fun x : ℝ => (x, θ))).continuousOn fun x hx => hx
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), Ψ (pt x θ) ∈ U i := ((h1 0 self_mem_Ici).mono
      Ioi_subset_Ici_self).eventually ((Uo i).mem_nhds (DU i hf))
  obtain ⟨x, h3, h4⟩ := (h2.and (Ioc_mem_nhdsGT hκ)).exists
  have box : ∀ t ∈ Ioc 0 κ, Ψ (pt t θ) ∈ N \ ⋃ i, Dᵢ i := fun t ht => near θ hθ t ht θ (by simpa
      using hκ.le)
  have m2 := inA i _ h3 (box x h4).2
  refine ⟨θ, hθ, (J1.trans (((ann i).joinedIn _ m1 _ m2).mono (annN i))).trans ?_⟩
  have hu : uIcc x κ ⊆ Ioc 0 κ := fun t ht => by rw [uIcc_of_le h4.2] at ht; exact ⟨h4.1.trans_le
      ht.1, ht.2⟩
  exact joined_of (S := N \ ⋃ i, Dᵢ i) (f := fun t => Ψ (pt t θ)) (a := x) (b := κ)
      (h1.mono fun t ht => (hu ht).1.le) fun t ht => box t (hu ht)

end MLC.ArcSys
end Final
