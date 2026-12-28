/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAA
public import LeanPool.MandelbrotLocalConnectivity.RenRedD

/-! # The tuning data, package A, II: from the critical value to the critical point

Paper proof: `notes-review/TunPackages-proof.md`, A4 and A5.
* `ql_of_sq`: if `G` is injective on the disk `D` (with `b ∈ D`) and `g = G ∘ f_b`, then `g :
  f_b⁻¹(D) → G(D)` is quadratic-like with critical point `0`;
* `pull_zero`: **a quadratic-like restriction of `f^n` with critical value `c` lifts by `f_c` to
  one with critical point `0`**, and `K` lifts too; `f^{n-1}` is an isomorphism `U' → f_c⁻¹(U)`;
* `exists_data`: `LitRen.Hyps.data` for a repelling point, without the hypothesis `Simple`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.StarRot
open MLC.Prim (fill)

variable {n : ℕ} {c : ℂ}

lemma f_diff (b : ℂ) : Differentiable ℂ (f b) := by simpa using Pseudo.f_iter_diff b 1

/-- **Quadratic-like maps by composition with `f_b`** -/
lemma ql_of_sq {G χ g : ℂ → ℂ} {D V : Set ℂ} {b : ℂ} (hχ : Unif χ D b)
    (hG : DifferentiableOn ℂ G D) (hi : InjOn G D) (hV : G '' D = V)
    (hg : ∀ z, f b z ∈ D → g z = G (f b z)) (hc : IsCompact (closure (f b ⁻¹' D)))
    (hs : closure (f b ⁻¹' D) ⊆ V) : QL g (f b ⁻¹' D) V :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hm : ∀ {t : ℂ}, t ∈ ball (0 : ℂ) 1 → χ t ∈ D := fun ht =>
    hχ.image ▸ mem_image_of_mem _ ht
  obtain ⟨ψ, M⟩ := LitRen.Mod.first hχ
  have e0 : ψ 0 = 0 := by
    have h1 := M.eq 0 b0
    rw [zero_pow two_ne_zero, hχ.zero] at h1
    have h2 : ψ 0 ^ 2 = 0 := by have h1 : ψ 0 ^ 2 + b = b := h1; linear_combination h1
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  have hbD : f b 0 ∈ D := by have h1 := hm b0; rw [hχ.zero] at h1; simpa [f] using h1
  refine
    ⟨⟨ψ, fun t => G (χ t), e0 ▸ M.src,
        ⟨hG.comp hχ.diff fun t ht => hm ht, fun a ha b hb e =>
          hχ.inj ha hb (hi (hm ha) (hm hb) e), ?_, ?_⟩,
        fun t ht => ?_⟩,
      hc, hs⟩
  · rw [← hV, ← hχ.image, image_image]
  · rw [hg 0 hbD, hχ.zero]; simp [f]
  · rw [hg _ (by rw [M.eq t ht]; exact hm (Mod.sq_ball ht)), M.eq t ht]

lemma pre_compact {b : ℂ} {A : Set ℂ} (h : IsCompact A) : IsCompact (f b ⁻¹' A) := by
  refine isCompact_of_isClosed_isBounded (h.isClosed.preimage (f_diff b).continuous) ?_
  obtain ⟨B, hB⟩ := h.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨B + ‖b‖ + 1, fun z hz => ?_⟩
  have h1 : ‖z ^ 2 + b‖ ≤ B := hB _ hz
  have h2 : ‖z‖ ^ 2 ≤ B + ‖b‖ := by
    rw [← norm_pow, show z ^ 2 = z ^ 2 + b - b by ring]; exact (norm_sub_le _ _).trans (by linarith)
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- **The lift to the critical point.** -/
theorem pull_zero {U' U : Set ℂ} {e : ℂ} (hn : 0 < n) (h : QE (f c)^[n] U' U e) (he : (f c)^[n]
    e = c) (hc : c ∈ U') :
    QL (f c)^[n] (f c ⁻¹' U') (f c ⁻¹' U) ∧ Kf (f c)^[n] (f c ⁻¹' U') = f c ⁻¹' Kf (f c)^[n]
        U' ∧ InjOn (f c)^[n - 1] U' ∧ (f c)^[n - 1] '' U' = f c ⁻¹' U := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hUo := McL.QE.opU h
  have hUs := McL.QE.scU h
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  rw [he] at h2
  have hs : ∀ z, f c ((f c)^[n - 1] z) = (f c)^[n] z := fun z => by rw [←
      Function.iterate_succ_apply' (f c), show (n - 1).succ = n by omega]
  have hs' : ∀ z, (f c)^[n - 1] (f c z) = (f c)^[n] z := fun z => by rw [←
      Function.iterate_succ_apply, show (n - 1).succ = n by omega]
  obtain ⟨ψ₀, M⟩ := LitRen.Mod.first h2
  have hm : ∀ {t : ℂ}, t ∈ ball (0 : ℂ) 1 → ψ t ∈ U' := fun ht => h1.image ▸ mem_image_of_mem _ ht
  -- `f^{n-1} ∘ ψ = ± ψ₀`
  set q : ℂ → ℂ := fun t => (f c)^[n - 1] (ψ t) with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) := (Pseudo.f_iter_diff c (n -
      1)).comp_differentiableOn h1.diff
  have hsq : ∀ t ∈ ball (0 : ℂ) 1, (q t - ψ₀ t) * (q t + ψ₀ t) = 0 := fun t ht => by
    have e1 : q t ^ 2 + c = φ (t ^ 2) := (hs _).trans (h3 t ht)
    have e2 : ψ₀ t ^ 2 + c = φ (t ^ 2) := M.eq t ht
    linear_combination e1 - e2
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ t ∈ ball (0 : ℂ) 1, q t = σ * ψ₀ t := by
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero ((hqd.sub M.src.diff).analyticOnNhd
        isOpen_ball) ((hqd.add M.src.diff).analyticOnNhd isOpen_ball) hsq (convex_ball (0 : ℂ)
        1).isPreconnected with h | h
    · exact ⟨1, one_pow 2, fun t ht => by have : q t - ψ₀ t = 0 := h t ht; linear_combination this⟩
    · exact ⟨-1, by norm_num, fun t ht => by
        have hsum : q t + ψ₀ t = 0 := h t ht
        linear_combination hsum⟩
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hi : InjOn (f c)^[n - 1] U' := by
    rw [← h1.image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h6 : q a = q b := hab
    rw [hσq a ha, hσq b hb] at h6
    rw [M.src.inj ha hb (mul_left_cancel₀ hσ0 h6)]
  have hsym : ∀ {z : ℂ}, f c (σ * z) = f c z := fun {z} => by simp only [f, mul_pow, hσ, one_mul]
  have him : (f c)^[n - 1] '' U' = f c ⁻¹' U := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← h1.image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      change f c ((f c)^[n - 1] (ψ t)) ∈ U
      rw [hs, h3 t ht, ← h2.image]; exact mem_image_of_mem _ (Mod.sq_ball ht)
    · intro hz
      have h6 : σ * z ∈ f c ⁻¹' U := by change f c (σ * z) ∈ U; rw [hsym]; exact hz
      obtain ⟨t, ht, e⟩ := M.ex h6
      refine ⟨ψ t, hm ht, ?_⟩
      change q t = z
      rw [hσq t ht, e, ← mul_assoc, ← pow_two, hσ, one_mul]
  have hne : U' ≠ univ := fun h => by
    rw [h, closure_univ] at h4; exact noncompact_univ ℂ h4
  obtain ⟨χ, hχ⟩ := riem hyps.riem hUo hUs hne hc
  have hcl : closure (f c ⁻¹' U') ⊆ f c ⁻¹' closure U' := closure_minimal (preimage_mono
      subset_closure) (isClosed_closure.preimage (f_diff c).continuous)
  refine ⟨ql_of_sq hχ (Pseudo.f_iter_diff c (n - 1)).differentiableOn hi him (fun z _ => (hs'
      z).symm) ((pre_compact h4).of_isClosed_subset isClosed_closure hcl) (hcl.trans
      (preimage_mono h5)), ?_, hi, him⟩
  ext z
  have hcm : ∀ k, f c (((f c)^[n])^[k] z) = ((f c)^[n])^[k] (f c z) := fun k =>
    (((Function.Commute.refl (f c)).iterate_right n).iterate_right k).eq z
  exact forall_congr' fun k => by rw [← hcm k]; rfl

/--
all data of a critical value sector at a repelling point (`LitRen.Hyps.data` without `Simple`)
-/
theorem exists_data (hc : c ∈ M) {y : ℂ} {t t' : ℝ}
    (C : Crit (Btt.Rb c) (fill c) (f c) n c y t t') (hr : 1 < ‖deriv (f c)^[n] y‖) :
    ∃ y' α U' U e, Data Btt.Rb c n y t t' y' α U' U e :=
  by
  have H := hyps
  have I := MilS.itf
  have X := H.dyn hc
  obtain ⟨y', hy', hne, hF, l1, l2, hm, U', U, e, hQ, he, hsub, hK⟩ :=
    pull_of H.riem I.jan I.rays I.boe I.eq I.land c hc n y t t' C hr
  obtain ⟨a, ha, b, hb, fa, fb, hall, hab, -⟩ := hQ.fix (Pseudo.f_iter_diff c n)
  have hd1 : deriv (f c)^[n] y ≠ 1 := fun h => by
    rw [h, norm_one] at hr
    exact lt_irrefl _ hr
  have key :
    ∀ α, α ∈ U' → (f c)^[n] α = α → α ≠ y → Pull (Btt.Rb c) (fill c) (f c) n y y' α t t' :=
    fun α h1 h2 h3 =>
    by
    have h4 : α ∈ HC.Kf (f c)^[n] U' := QE.fix_mem h1 h2
    rw [hK] at h4
    exact ⟨hy', hne, hF, l1, l2, hm, h4.1, h2, h3, h4.2 0⟩
  have hw : y ∈ U' :=
    by
    have h1 := base_mem X C fun θ hθ u hu => X.mem_sec'' C hy' hθ hu
    have h2 : y ∈ HC.Kf (f c)^[n] U' := by rw [hK]; exact ⟨C.mem,
      fun k => by rw [Function.iterate_fixed C.fix]; exact h1⟩
    exact h2 0
  rcases hall y hw C.fix with h | h
  · subst h
    have hab' : y ≠ b := fun h => hd1 (hab h)
    exact ⟨y', b, U', U, e, C, key b hb fb hab'.symm, hQ, he, hsub, hK, hr, hw, hb, hall⟩
  · subst h
    have hab' : a ≠ y := fun h => hd1 (h ▸ hab h)
    exact
      ⟨y', a, U', U, e, C, key a ha fa hab', hQ, he, hsub, hK, hr, hw, ha, fun z hz hz' =>
        (hall z hz hz').symm⟩

end MLC.Tn
