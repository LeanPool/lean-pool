/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitA
public import LeanPool.MandelbrotLocalConnectivity.Crossing

/-!
# Complex conjugation of quadratic-like maps

If `f_c^p : U → V` is quadratic-like, of class `y`, renormalizable of one of the types, the
conjugate restriction of `f_{cBar}^p` has the same property, with the class `yBar`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Lit
open MLC.HC

/-- complex conjugation -/
local notation "σ" => (starRingEnd ℂ : ℂ → ℂ)

lemma ss (z : ℂ) : σ (σ z) = z := Complex.conj_conj z

lemma cont_s : Continuous σ := Complex.continuous_conj

lemma pre_eq_image (U : Set ℂ) : σ ⁻¹' U = σ '' U := by
  ext z; exact ⟨fun h => ⟨σ z, h, ss z⟩, by rintro ⟨w, hw, rfl⟩; change σ (σ w) ∈ U; rwa [ss]⟩

lemma it (c z : ℂ) (n : ℕ) : (f (σ c))^[n] z = σ ((f c)^[n] (σ z)) := by
  rw [← Crossing.iterate_conj, ss]

lemma closure_pre (U : Set ℂ) : closure (σ ⁻¹' U) = σ ⁻¹' closure U :=
  (Complex.conjCLE.toHomeomorph.preimage_closure U).symm

lemma compact_pre {A : Set ℂ} (h : IsCompact A) : IsCompact (σ ⁻¹' A) := by
  rw [pre_eq_image]; exact h.image cont_s

lemma conn_pre {A : Set ℂ} (h : IsConnected A) : IsConnected (σ ⁻¹' A) := by
  rw [pre_eq_image]; exact h.image _ cont_s.continuousOn

lemma itit (c z : ℂ) (p n : ℕ) : ((f (σ c))^[p])^[n] z = σ (((f c)^[p])^[n] (σ z)) := by
  rw [← Function.iterate_mul, ← Function.iterate_mul, it]

lemma Kf_conj (c : ℂ) (p : ℕ) (U : Set ℂ) : Kf (f (σ c))^[p] (σ ⁻¹' U) = σ ⁻¹' Kf (f c)^[p] U := by
  ext z
  refine forall_congr' fun n => ?_
  rw [itit]; change σ (σ _) ∈ U ↔ _; rw [ss]

lemma image_conj (c : ℂ) (i : ℕ) (K : Set ℂ) :
    (f (σ c))^[i] '' (σ ⁻¹' K) = σ ⁻¹' ((f c)^[i] '' K) :=
  by
  rw [pre_eq_image, pre_eq_image, image_image, image_image]
  refine image_congr fun z _ => ?_
  rw [it, ss]

lemma simply_pre {U : Set ℂ} (h : IsSimplyConnected U) : IsSimplyConnected (σ ⁻¹' U) :=
  by
  have e : (σ ⁻¹' U : Set ℂ) ≃ₜ U :=
    { toFun := fun z => ⟨σ z, z.property⟩,
      invFun := fun z => ⟨σ z, by change σ (σ z) ∈ U; rw [ss]; exact z.property⟩
      left_inv := fun z => Subtype.ext (ss z), right_inv := fun z => Subtype.ext (ss z)
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have := h.simplyConnectedSpace
  have h2 : SimplyConnectedSpace (σ ⁻¹' U : Set ℂ) := e.toHomotopyEquiv.simplyConnectedSpace
  exact h2

lemma topQL_conj {c : ℂ} {p : ℕ} {U V : Set ℂ} (h : TopQL c p U V) :
    TopQL (σ c) p (σ ⁻¹' U) (σ ⁻¹' V) :=
  by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  have hpre : ∀ A : Set ℂ, σ ⁻¹' U ∩ (f (σ c))^[p] ⁻¹' A = σ ⁻¹' (U ∩ (f c)^[p] ⁻¹' (σ ⁻¹' A)) :=
      fun A => by
    ext z; change σ z ∈ U ∧ (f (σ c))^[p] z ∈ A ↔ σ z ∈ U ∧ σ ((f c)^[p] (σ z)) ∈ A; rw [it]
  refine
    ⟨a1.preimage cont_s, a2.preimage cont_s, simply_pre a3, simply_pre a4, ?_, ?_,
      fun z hz => ?_, fun A hA hAc => ?_, ?_, fun z hz hd => ?_, fun v hv => ?_⟩
  · rw [closure_pre]; exact compact_pre a5
  · rw [closure_pre]; exact preimage_mono a6
  · change σ ((f (σ c))^[p] z) ∈ V; rw [it, ss]; exact a7 hz
  · rw [hpre]
    exact
      compact_pre
        (a8 _ (fun z hz => by have := hA hz; rwa [mem_preimage, ss] at this)
          (compact_pre hAc))
  · change σ 0 ∈ U; rwa [map_zero]
  · have e : (f (σ c))^[p] = σ ∘ (f c)^[p] ∘ σ := funext fun z => it c z p
    rw [e, deriv_conj_conj] at hd
    have hd' : deriv (f c)^[p] (σ z) = 0 := by simpa using hd
    have := a10 _ hz hd'
    simpa using this
  · rw [hpre, pre_eq_image, (starRingEnd ℂ).injective.injOn.encard_image]
    have : σ ⁻¹' { v } = {σ v} := by
      ext z; constructor
      · intro h; rw [← show σ z = v from h, mem_singleton_iff, ss]
      · rintro rfl; exact ss v
    rw [this]; exact a11 _ hv

lemma disjType_conj {c : ℂ} {p : ℕ} (h : DisjType c p) : DisjType (σ c) p := by
  obtain ⟨h1, U, V, q, hK, hd⟩ := h
  refine ⟨h1, _, _, topQL_conj q, by rw [Kf_conj]; exact conn_pre hK, fun i k hi hk => ?_⟩
  rw [Kf_conj, image_conj, image_conj]; exact (hd i k hi hk).preimage _

lemma renorm_conj {c : ℂ} {p : ℕ} (h : Renorm c p) : Renorm (σ c) p :=
  by
  obtain ⟨h1, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ :=
    h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
    topQL_conj (⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ : TopQL c p U V)
  refine ⟨h1, _, _, σ β, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_⟩
  have e := Kf_conj c p U
  have e2 : σ ⁻¹' Kf (f c)^[p] U \ {σ β} = σ ⁻¹' (Kf (f c)^[p] U \ { β }) :=
    by
    ext z
    refine and_congr Iff.rfl (not_congr ⟨fun h => ?_, fun h => ?_⟩)
    · rw [show z = σ β from h]; exact ss β
    · rw [mem_singleton_iff, ← show σ z = β from h, ss]
  change
    IsConnected (Kf (f (σ c))^[p] (σ ⁻¹' U)) ∧
      σ β ∈ Kf (f (σ c))^[p] (σ ⁻¹' U) ∧
        (f (σ c))^[p] (σ β) = σ β ∧
          IsConnected (Kf (f (σ c))^[p] (σ ⁻¹' U) \ {σ β}) ∧
            ∀ i k,
              i < k →
                k < p →
                  ∀
                    z ∈
                      (f (σ c))^[i] '' Kf (f (σ c))^[p] (σ ⁻¹' U) ∩
                        (f (σ c))^[k] '' Kf (f (σ c))^[p] (σ ⁻¹' U),
                    z = (f (σ c))^[i] (σ β) ∧ z = (f (σ c))^[k] (σ β)
  rw [e, e2]
  refine ⟨conn_pre b1, ?_, by rw [it, ss, b3], conn_pre b4, fun i k hik hk z hz => ?_⟩
  · change σ (σ β) ∈ Kf (f c)^[p] U; rw [ss]; exact b2
  · rw [image_conj, image_conj] at hz
    obtain ⟨h2, h3⟩ := b5 i k hik hk (σ z) hz
    exact ⟨by rw [it, ss, ← h2, ss], by rw [it, ss, ← h3, ss]⟩

lemma unif_conj {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) :
    Unif (σ ∘ ψ ∘ σ) (σ ⁻¹' U) (σ a) :=
  by
  have hb : ∀ z ∈ ball (0 : ℂ) 1, σ z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, ?_, by simp [h.zero]⟩
  · have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hb z hz))).conj_conj
    rw [ss] at h1; exact h1.differentiableWithinAt
  · exact
      (starRingEnd ℂ).injective (h.inj (hb z hz) (hb z' hz') ((starRingEnd ℂ).injective e))
  · rw [← h.image, pre_eq_image, image_comp, image_comp]
    congr 2
    ext z; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hb y hy, fun hz => ⟨_, hb z hz, ss z⟩⟩

lemma QL_conj {c : ℂ} {p : ℕ} {U V : Set ℂ} (h : QL (f c)^[p] U V) :
    QL (f (σ c))^[p] (σ ⁻¹' U) (σ ⁻¹' V) :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨⟨_, σ ∘ φ ∘ σ, by simpa using unif_conj h1, ?_, fun t ht => ?_⟩, ?_, ?_⟩
  · have := unif_conj h2; rwa [it, map_zero]
  · have ht' : σ t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at ht ⊢
      rwa [Complex.norm_conj]
    rw [it]; simp only [Function.comp_apply, ss]
    rw [h3 _ ht', map_pow]
  · rw [closure_pre]
    exact compact_pre h4
  · rw [closure_pre]
    exact preimage_mono h5

lemma ae_conj {N : Set ℂ} {P : ℂ → Prop} (h : ∀ᵐ z ∂(volume.restrict N), P z) :
    ∀ᵐ z ∂(volume.restrict (σ ⁻¹' N)), P (σ z) :=
  ((Complex.conjLIE.measurePreserving.restrict_preimage_emb
          Complex.conjLIE.toHomeomorph.measurableEmbedding N).quasiMeasurePreserving).ae
    h

lemma hyb_conj {c y : ℂ} {p : ℕ} {K : Set ℂ} (h : Hyb (f c)^[p] K y) :
    Hyb (f (σ c))^[p] (σ ⁻¹' K) (σ y) :=
  by
  obtain ⟨N, h, H, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
  have hds : ∀ a b : ℂ, dist (σ a) (σ b) = dist a b := Complex.dist_conj_conj
  refine
    ⟨σ ⁻¹' N, σ ∘ h ∘ σ, H, k1.preimage cont_s, preimage_mono k2,
      cont_s.comp_continuousOn (k3.comp cont_s.continuousOn fun _ hz => hz),
      fun a ha b hb e => (starRingEnd ℂ).injective (k4 ha hb ((starRingEnd ℂ).injective e)),
      fun z hz => ?_, ?_, fun z hz hz' => ?_, ?_, ?_⟩
  · filter_upwards [k5 _ hz] with r hr a b ha hb
    simp only [Function.comp_apply, hds]
    exact hr _ _ (by rw [hds]; exact ha) (by rw [hds]; exact hb)
  · filter_upwards [ae_conj k6] with z hz
    have e :
      fderiv ℝ (σ ∘ h ∘ σ) z =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          ((fderiv ℝ h (σ z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) :=
      by
      have e1 := Complex.conjCLE.comp_fderiv (f := h ∘ σ) (x := z)
      have e2 := Complex.conjCLE.comp_right_fderiv (f := h) (x := z)
      exact e1.trans (congrArg _ e2)
    rw [e]
    have := LinearMap.det_conj (fderiv ℝ h (σ z) : ℂ →ₗ[ℝ] ℂ) Complex.conjCLE.toLinearEquiv
    exact hz.trans_eq this.symm
  · have h1 : (f c)^[p] (σ z) ∈ N := by rw [mem_preimage, it, ss] at hz'; exact hz'
    change σ (h (σ ((f (σ c))^[p] z))) = f (σ y) (σ (h (σ z)))
    rw [it, ss, k7 _ hz h1]; exact (Crossing.iterate_conj y _ 1).symm
  · have e : (σ ∘ h ∘ σ) '' (σ ⁻¹' K) = σ ⁻¹' (h '' K) :=
      by
      rw [pre_eq_image, pre_eq_image, image_image, image_image]
      exact image_congr fun z _ => by simp only [Function.comp_apply, ss]
    rw [e, k8]
    ext z
    change
      Bornology.IsBounded (range fun n : ℕ => (f y)^[n] (σ z)) ↔
        Bornology.IsBounded (range fun n : ℕ => (f (σ y))^[n] z)
    simp only [isBounded_iff_forall_norm_le, forall_mem_range, it y, Complex.norm_conj]
  · filter_upwards [ae_conj k9] with z hz
    have := hz.conj_conj
    rwa [ss] at this

/-- **the conjugate of a map of class `y` has class `yBar`** -/
lemma cls_conj {c y : ℂ} {p : ℕ} {U : Set ℂ} (h : Cls y (f c)^[p] U) :
    Cls (σ y) (f (σ c))^[p] (σ ⁻¹' U) :=
  by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Cls
  rw [Kf_conj]
  exact ⟨by rw [mem_preimage, map_zero]; exact h1, conn_pre h2, hyb_conj h3⟩

end MLC.Lit
