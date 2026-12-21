/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Resolvent

/-! # The bounded form algebra and cutoff functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

namespace IsDirichlet

private def clip (M x : ℝ) := min M (max (-M) x)

private theorem clip_lip (M : ℝ) : LipschitzWith 1 (clip M) := by
  unfold clip
  simpa using (LipschitzWith.const M).min ((LipschitzWith.const (-M)).max
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))

private theorem clip_eq (M x : ℝ) (hx : |x| ≤ M) : clip M x = x := by
  rw [clip,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

private theorem clip_sq (M : ℝ) (hm : 0 < M) :
    LipschitzWith 1 (fun x => (clip M x)^2 / (2*M)) := by
  have b (x : ℝ) : |clip M x| ≤ M :=
    abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have a := (clip_lip M).dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at a ⊢
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*M),div_le_iff₀ (by positivity),
    sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul a ((abs_add_le _ _).trans (by linarith [b x,b y]))
    (abs_nonneg _) (abs_nonneg _)

variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

include h

theorem bounded_clip (u : F) {M : ℝ} (hm : 0 ≤ M) :
    ∃ b : F, (∀ᵐ x ∂μ, |D.j b x| ≤ M ∧ (|D.j u x| ≤ M → D.j b x = D.j u x)) ∧
      D.energy b b ≤ D.energy u u := by
  obtain ⟨b,e,k⟩ := h.normal_contraction _ (clip_eq M 0 (by simpa)) (clip_lip M) u
  refine ⟨b,?_,k⟩
  filter_upwards [e] with x hx
  rw [hx, Function.comp_apply]
  exact ⟨abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩,clip_eq M _⟩

theorem bounded_square (u : F) {M : ℝ} (hm : 0 < M)
    (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) :
    ∃ b : F, (∀ᵐ x ∂μ, D.j b x = (D.j u x)^2) ∧
      D.energy b b ≤ (2*M)^2 * D.energy u u := by
  obtain ⟨b,e,k⟩ := h.normal_contraction _ (by rw [clip_eq M 0 (by simpa using hm.le)]; simp)
    (clip_sq M hm) u
  refine ⟨(2*M) • b,?_,?_⟩
  · rw [map_smul]
    filter_upwards [e,hu,Lp.coeFn_smul (2*M) (D.j b)] with x he hx hs
    rw [hs,Pi.smul_apply,smul_eq_mul,he,Function.comp_apply,clip_eq M _ hx]
    field_simp
  rw [map_smul D.energy]
  change 2*M * D.energy b ((2*M) • b) ≤ _
  rw [map_smul,smul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

theorem bounded_product (u v : F) {M N : ℝ}
    (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (hv : ∀ᵐ x ∂μ, |D.j v x| ≤ N) :
    ∃ b : F, ∀ᵐ x ∂μ, D.j b x = D.j u x * D.j v x := by
  let R := |M| + |N| + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨a,ha,_⟩ := h.bounded_square u hr
    (hu.mono fun _ hx => hx.trans (by unfold R; linarith [le_abs_self M, abs_nonneg N]))
  obtain ⟨b,hb,_⟩ := h.bounded_square v hr
    (hv.mono fun _ hx => hx.trans (by unfold R; linarith [le_abs_self N, abs_nonneg M]))
  obtain ⟨c,hc,_⟩ := h.bounded_square (u+v) hr (by
    rw [map_add]
    filter_upwards [hu,hv,Lp.coeFn_add (D.j u) (D.j v)] with x hx hy he
    rw [he,Pi.add_apply]
    exact (abs_add_le _ _).trans (by unfold R; linarith [le_abs_self M,le_abs_self N]))
  refine ⟨(1/2:ℝ) • (c-(a+b)),?_⟩
  rw [map_add] at hc
  rw [map_smul,map_sub,map_add]
  filter_upwards [ha,hb,hc,Lp.coeFn_add (D.j u) (D.j v),Lp.coeFn_add (D.j a) (D.j b),
    Lp.coeFn_sub (D.j c) (D.j a+D.j b),Lp.coeFn_smul (1/2:ℝ) (D.j c-(D.j a+D.j b))]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h7,Pi.smul_apply,smul_eq_mul,h6,Pi.sub_apply,h5,Pi.add_apply,h3,h4,Pi.add_apply,h1,h2]
  ring


theorem cutoff {K U : Set X} (hk : IsCompact K) (ho : IsOpen U) (hi : K ⊆ U) :
    ∃ b : F, ∃ ψ : X → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
      ⇑(D.j b) =ᵐ[μ] ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ EqOn ψ 1 K ∧ tsupport ψ ⊆ U := by
  obtain ⟨V,hv,hkV,hVU,_⟩ := exists_open_between_and_isCompact_closure hk ho hi
  obtain ⟨g,hg,hz,hgc,_⟩ := exists_continuous_one_zero_of_isCompact hk hv.isClosed_compl
    (disjoint_compl_right.mono_left hkV)
  obtain ⟨a,f,cf,_,he,ha⟩ := h.uniform g g.continuous hgc (1/4) (by norm_num)
  let φ (r : ℝ) := min 1 (max 0 (r-1))
  have hl : LipschitzWith 1 φ := by
    have e : LipschitzWith 1 (fun r : ℝ => r-1) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      simp [Real.dist_eq]
    simpa [φ] using (LipschitzWith.const 1).min ((LipschitzWith.const 0).max e)
  obtain ⟨b,hb,_⟩ := h.normal_contraction φ (by norm_num [φ]) hl ((3:ℝ) • a)
  let ψ := fun x => φ (3 * f x)
  have s : tsupport ψ ⊆ closure V := by
    apply closure_mono
    intro x hx
    by_contra hn
    have i := ha x
    rw [show g x = 0 from hz hn] at i
    apply hx
    unfold ψ φ
    rw [max_eq_left (by linarith [(abs_lt.mp i).2]),min_eq_right zero_le_one]
  refine ⟨b,ψ,hl.continuous.comp (continuous_const.mul cf),
    IsCompact.of_isClosed_subset ?_ (isClosed_tsupport _) s,?_,?_,?_,s.trans hVU⟩
  · assumption
  · rw [map_smul] at hb
    filter_upwards [hb,he,Lp.coeFn_smul (3:ℝ) (D.j a)] with x h1 h2 h3
    rw [h1,Function.comp_apply,h3,Pi.smul_apply,smul_eq_mul,h2]
  · exact fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  intro x hx
  have i := ha x
  rw [show g x = 1 from hg hx] at i
  exact min_eq_left (le_max_of_le_right (by linarith [(abs_lt.mp i).1]))

end IsDirichlet
end
end LiYau.FormData
