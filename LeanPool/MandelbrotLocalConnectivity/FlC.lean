/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlB
public import LeanPool.MandelbrotLocalConnectivity.PwE

/-!
# Filled annular covers, and lifts to them

`notes-review/Bounds-blueprint.md`, packages A6b, A6c. `Filled U 𝒦 K h P D K' ρ E`: `D` is the
annular cover of `U ∖ 𝒦` at `K`, with `K` filled in.

* `glue`: a function on the strip and a function near `K` that agree near the lower line give one
  holomorphic function.
* `lift_uniq`: lifts through `ρ` are unique.
* `lift_filled`: a map `G : D₁ → U` that has a lift near `K₁'` has a global lift `D₁ → D`, and a
  degree `d` in the strips.
* `lift_disk`: a disk `O ⊆ U` with `O ∩ 𝒦 = K` lifts to `D`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Fl
open MLC.Funnel MLC.CoverFacts MLC.ArmLoop
open MLC.Unif (Hull)

/--
`D` is the annular cover of `U ∖ 𝒦` at `K` (given by `P`, height `h`), with `K` filled in as the
copy `K'`; `E` is the strip chart of `D ∖ K'`
-/
structure Filled (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ) :
    Prop where
  k_cpt : IsCompact K
  k_conn : IsConnected K
  k_full : IsPreconnected Kᶜ
  k_nt : K.Nontrivial
  k_sub : K ⊆ 𝒦
  ac : AC K (U \ 𝒦) P h
  disk : ∃ ψ a, Unif ψ D a
  bdd : Bornology.IsBounded D
  sub : K' ⊆ D
  cpt : IsCompact K'
  conn : IsConnected K'
  full : IsPreconnected K'ᶜ
  holo : DifferentiableOn ℂ ρ D
  imm : ∀ z ∈ D, deriv ρ z ≠ 0
  maps : MapsTo ρ D U
  near : ∃ O, IsOpen O ∧ K' ⊆ O ∧ O ⊆ D ∧ InjOn ρ O
  img : ρ '' K' = K
  pre : D ∩ ρ ⁻¹' 𝒦 = K'
  e_holo : DifferentiableOn ℂ E (S h)
  e_per : ∀ z ∈ S h, E (z + 1) = E z
  e_img : E '' S h = D \ K'
  e_inj : ∀ z ∈ S h, ∀ w ∈ S h, E z = E w → ∃ n : ℤ, w = z + n
  e_lift : ∀ z ∈ S h, ρ (E z) = P z
  e_low : ∀ O, IsOpen O → K' ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → E z ∈ O

/-! ## General lemmas -/

/-- the inverse of an injective holomorphic map -/
lemma exists_inv {ρ : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) (hd : DifferentiableOn ℂ ρ N)
    (hi : InjOn ρ N) :
    ∃ σ : ℂ → ℂ,
      IsOpen (ρ '' N) ∧
        DifferentiableOn ℂ σ (ρ '' N) ∧
          MapsTo σ (ρ '' N) N ∧ (∀ x ∈ ρ '' N, ρ (σ x) = x) ∧ ∀ z ∈ N, σ (ρ z) = z :=
  by
  have h1 : IsOpen (ρ '' N) := Short.isOpen_image hN hd hi
  have h2 : MapsTo (invFunOn ρ N) (ρ '' N) N := fun x hx => invFunOn_mem hx
  have h3 : ∀ x ∈ ρ '' N, ρ (invFunOn ρ N x) = x := fun x hx => invFunOn_eq hx
  have h4 : ∀ z ∈ N, invFunOn ρ N (ρ z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  refine
    ⟨invFunOn ρ N, h1,
      Harnack.differentiableOn_of_lift h1 differentiableOn_id ?_ h3 fun x hx =>
        ⟨deriv ρ (invFunOn ρ N x), Koebe.deriv_ne_zero_of_injOn hN hd hi (h2 hx),
          (hd.analyticAt (hN.mem_nhds (h2 hx))).hasStrictDerivAt⟩,
      h2, h3, h4⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ContinuousAt.continuousWithinAt fun W hW => ?_
  rw [h4 z hz] at hW
  obtain ⟨W', w1, w2, w3⟩ := _root_.mem_nhds_iff.1 hW
  refine
    mem_map.2
      (mem_of_superset
        ((Short.isOpen_image (w2.inter hN) (hd.mono inter_subset_right)
              (hi.mono inter_subset_right)).mem_nhds
          ⟨z, ⟨w3, hz⟩, rfl⟩)
        ?_)
  rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  rw [mem_preimage, h4 y hy']; exact w1 hy

lemma inj_near {ρ : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hd : DifferentiableOn ℂ ρ D) {z : ℂ}
    (hz : z ∈ D) (h : deriv ρ z ≠ 0) : ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧ InjOn ρ V :=
  by
  have h1 := ((hd.analyticAt (hD.mem_nhds hz)).hasStrictDerivAt).hasStrictFDerivAt_equiv h
  exact
    ⟨_, (h1.toOpenPartialHomeomorph ρ).open_source.inter hD,
      ⟨h1.mem_toOpenPartialHomeomorph_source, hz⟩, inter_subset_right,
      (h1.toOpenPartialHomeomorph ρ).injOn.mono inter_subset_left⟩

/-- lifts through a local homeomorphism are unique on connected sets -/
theorem lift_uniq {T : Type*} [TopologicalSpace T] {D : Set ℂ} {C : Set T} {ρ : ℂ → ℂ}
    {f g : T → ℂ} (hD : IsOpen D) (hC : IsPreconnected C) (hd : DifferentiableOn ℂ ρ D)
    (hi : ∀ z ∈ D, deriv ρ z ≠ 0) (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hm : MapsTo f C D) (he : ∀ x ∈ C, ρ (f x) = ρ (g x)) {x₀ : T} (hx : x₀ ∈ C)
    (h0 : f x₀ = g x₀) : EqOn f g C :=
  lift_eq hC hf hg
    (fun t ht => by
      obtain ⟨V, v1, v2, -, v3⟩ := inj_near hD hd (hm ht) (hi _ (hm ht))
      exact ⟨V, v1, v2, v3⟩)
    he hx h0

/--
Glueing. `Q` is a chart of `X ∖ K` by the strip, `f` is a function of the strip that descends,
`g₀` is a function near `K`, and `f = g₀ ∘ Q` near the lower line.
-/
theorem glue {X K N : Set ℂ} {h t : ℝ} {Q f g₀ : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (S h))
    (hQ' : ∀ z ∈ S h, deriv Q z ≠ 0) (hQK : ∀ z ∈ S h, Q z ∉ K)
    (hon : ∀ x ∈ X, x ∉ K → ∃ z ∈ S h, Q z = x) (hf : DifferentiableOn ℂ f (S h))
    (hd : ∀ z ∈ S h, ∀ w ∈ S h, Q z = Q w → f z = f w) (hN : IsOpen N) (hKN : K ⊆ N)
    (hg : DifferentiableOn ℂ g₀ N) (he : ∀ z ∈ S h, z.im < t → f z = g₀ (Q z))
    (ht : ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ S h, z.im < t ∧ Q z = u) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g X ∧
        (∀ z ∈ S h, g (Q z) = f z) ∧ ∃ N', N' ⊆ N ∧ IsOpen N' ∧ K ⊆ N' ∧ EqOn g g₀ N' :=
  by
  classical
  obtain ⟨O, o1, o2, o3⟩ := ht
  let g : ℂ → ℂ := fun x => if x ∈ K then g₀ x else f (invFunOn Q (S h) x)
  have g1 : ∀ z ∈ S h, g (Q z) = f z := fun z hz =>
    by
    simp only [g, ite_eq_right (hQK z hz)]
    exact hd _ (invFunOn_mem ⟨z, hz, rfl⟩) _ hz (invFunOn_eq ⟨z, hz, rfl⟩)
  have g2 : EqOn g g₀ (N ∩ O) := fun x hx =>
    by
    by_cases hxK : x ∈ K
    · simp only [g, ite_eq_left hxK]
    · obtain ⟨z, hz, hz', rfl⟩ := o3 x hx.2 hxK
      rw [g1 z hz, he z hz hz']
  refine
    ⟨g, fun x hx => ?_, g1, N ∩ O, inter_subset_left, hN.inter o1, subset_inter hKN o2, g2⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hxK : x ∈ K
  · have h1 : N ∩ O ∈ 𝓝 x := (hN.inter o1).mem_nhds ⟨hKN hxK, o2 hxK⟩
    exact
      ((hg.differentiableAt (hN.mem_nhds (hKN hxK))).congr_of_eventuallyEq
        (by filter_upwards [h1] with y hy using g2 hy))
  · obtain ⟨z, hz, rfl⟩ := hon x hx hxK
    obtain ⟨V, v1, v2, v3, v4⟩ := inj_near (isOpen_S h) hQ hz (hQ' z hz)
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv v1 (hQ.mono v3) v4
    have h1 : DifferentiableOn ℂ (fun y => f (σ y)) (Q '' V) :=
      hf.comp s2 fun y hy => v3 (s3 hy)
    refine (h1.differentiableAt (s1.mem_nhds ⟨z, v2, rfl⟩)).congr_of_eventuallyEq ?_
    filter_upwards [s1.mem_nhds ⟨z, v2, rfl⟩] with y hy
    conv_lhs => rw [← s4 y hy]
    exact g1 _ (v3 (s3 hy))

lemma S_im (h t : ℝ) : S h ∩ {z | z.im < t} = S (min h t) := by
  ext z; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, lt_min h2 h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (lt_min_iff.1 h2).1⟩, (lt_min_iff.1 h2).2⟩

lemma add_one_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) : z + 1 ∈ S h := by
  exact_mod_cast CanonProof.add_mem hz 1

namespace Filled
variable {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
  (F : Filled U 𝒦 K h P D K' ρ E)
include F

lemma d_open : IsOpen D := by
  obtain ⟨ψ, a, h1⟩ := F.disk
  rw [← h1.image]; exact Short.isOpen_image isOpen_ball h1.diff h1.inj

lemma d_conn : IsConnected D := by
  obtain ⟨ψ, a, h1⟩ := F.disk
  rw [← h1.image];
  exact
    ⟨⟨_, 0, mem_ball_self one_pos, rfl⟩,
      (convex_ball _ _).isPreconnected.image _ h1.diff.continuousOn⟩

lemma e_maps {z : ℂ} (hz : z ∈ S h) : E z ∈ D \ K' := F.e_img ▸ mem_image_of_mem E hz

lemma e_int {z : ℂ} (hz : z ∈ S h) (n : ℤ) : E (z + n) = E z := by
  rw [per_int (f := E) (c := 0) (fun z hz => by rw [F.e_per z hz, add_zero]) hz]; ring

lemma e_deriv {z : ℂ} (hz : z ∈ S h) : deriv E z ≠ 0 := fun h0 =>
  F.ac.deriv_ne z hz
    (by
      have h1 :=
        (F.holo.differentiableAt (F.d_open.mem_nhds (F.e_maps hz).1)).hasDerivAt.comp z
          (F.e_holo.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
      rw [h0, mul_zero] at h1
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [(isOpen_S h).mem_nhds hz] with y hy using (F.e_lift y hy).symm)

lemma e_onto' {x : ℂ} (hx : x ∈ D) (h1 : x ∉ K') : ∃ z ∈ S h, E z = x := by
  have : x ∈ E '' S h := by rw [F.e_img]; exact ⟨hx, h1⟩
  exact this

/-- a point of `D` over `U ∖ 𝒦` is in the strip chart -/
lemma e_onto {x : ℂ} (hx : x ∈ D) (h1 : ρ x ∉ 𝒦) : ∃ z ∈ S h, E z = x :=
  F.e_onto' hx fun h2 => h1 (F.k_sub (F.img ▸ mem_image_of_mem ρ h2))

/-- near `K'` the strip chart is onto, with small heights -/
lemma e_near {t : ℝ} (ht : 0 < t) :
    ∃ O, IsOpen O ∧ K' ⊆ O ∧ ∀ u ∈ O, u ∉ K' → ∃ z ∈ S h, z.im < t ∧ E z = u :=
  by
  obtain ⟨N, n1, n2, n3, n4⟩ := F.near
  obtain ⟨ε, e1, e2⟩ := F.e_low N n1 n2
  obtain ⟨O, o1, o2, o3⟩ := F.ac.onto (min ε t) (lt_min e1 ht)
  refine
    ⟨N ∩ ρ ⁻¹' O, (F.holo.continuousOn.mono n3).isOpen_inter_preimage n1 o1, fun x hx =>
      ⟨n2 hx, o2 (F.img ▸ mem_image_of_mem ρ hx)⟩, fun u hu hu' => ?_⟩
  obtain ⟨z, hz, hz', e⟩ := o3 _ hu.2 fun h1 => hu' (F.pre ▸ ⟨n3 hu.1, F.k_sub h1⟩)
  exact
    ⟨z, hz, hz'.trans_le (min_le_right _ _),
      n4 (e2 z hz (hz'.trans_le (min_le_left _ _))) hu.1 (by rw [F.e_lift z hz, e])⟩

/--
**The lift in the strips.** `c : S h₁ → U ∖ 𝒦` is periodic; near the lower line it has a periodic
lift `l₀` to `D`. Then it has a periodic lift `E ∘ T`, which is `l₀` near the lower line.
-/
theorem lift_strip {h₁ t : ℝ} {c l₀ : ℂ → ℂ} (hh₁ : 0 < h₁) (ht : 0 < t)
    (hc : DifferentiableOn ℂ c (S h₁)) (hm : MapsTo c (S h₁) (U \ 𝒦))
    (hp : ∀ z ∈ S h₁, c (z + 1) = c z) (hl : ContinuousOn l₀ (S (min h₁ t)))
    (hlm : MapsTo l₀ (S (min h₁ t)) D) (hle : ∀ z ∈ S (min h₁ t), ρ (l₀ z) = c z)
    (hlp : ∀ z ∈ S (min h₁ t), l₀ (z + 1) = l₀ z) :
    ∃ (T : ℂ → ℂ) (d : ℤ),
      DifferentiableOn ℂ T (S h₁) ∧
        MapsTo T (S h₁) (S h) ∧
          (∀ z ∈ S h₁, ρ (E (T z)) = c z) ∧
            (∀ z ∈ S h₁, z.im < t → E (T z) = l₀ z) ∧ ∀ z ∈ S h₁, T (z + 1) = T z + d :=
  by
  have hm0 : 0 < min h₁ t := lt_min hh₁ ht
  have hsub : S (min h₁ t) ⊆ S h₁ := S_mono (min_le_left _ _)
  set z₁ : ℂ := ((min h₁ t / 2 : ℝ) : ℂ) * I
  have hz₁ : z₁ ∈ S (min h₁ t) := by
    constructor <;> simp only [z₁, im_ofReal_mul, I_im, mul_one] <;> linarith
  obtain ⟨w, hw, hw'⟩ := F.e_onto (hlm hz₁) (by rw [hle z₁ hz₁]; exact (hm (hsub hz₁)).2)
  obtain ⟨T, t1, t2, t3, t4⟩ :=
    F.ac.lift _ (convex_S h₁) c hc.continuousOn hm z₁ (hsub hz₁) w hw
      (by rw [← F.e_lift w hw, hw', hle z₁ hz₁])
  have hET : ContinuousOn (fun z => E (T z)) (S h₁) := F.e_holo.continuousOn.comp t1 t2
  have hρ : ∀ z ∈ S h₁, ρ (E (T z)) = c z := fun z hz => by rw [F.e_lift _ (t2 hz), t3 z hz]
  have k1 : EqOn (fun z => E (T z)) l₀ (S (min h₁ t)) :=
    lift_uniq F.d_open (convex_S _).isPreconnected F.holo F.imm (hET.mono hsub) hl
      (fun z hz => (F.e_maps (t2 (hsub hz))).1)
      (fun z hz => by rw [hρ z (hsub hz), hle z hz]) hz₁ (by simp only [t4, hw'])
  obtain ⟨d, hd⟩ :=
    F.e_inj _ (t2 (hsub hz₁)) _ (t2 (add_one_mem (hsub hz₁)))
      (((k1 hz₁).trans (hlp _ hz₁).symm).trans (k1 (add_one_mem hz₁)).symm)
  refine
    ⟨T, d, F.ac.lift_diff (isOpen_S h₁) hc t1 t2 t3, t2, hρ, fun z hz hz' =>
      k1 (S_im h₁ t ▸ ⟨hz, hz'⟩), ?_⟩
  refine
    F.ac.uniq (convex_S h₁).isPreconnected
      (t1.comp (by fun_prop) fun z hz => add_one_mem hz) (t1.add continuousOn_const)
      (fun z hz => t2 (add_one_mem hz)) (fun z hz => ?_) (hsub hz₁) hd
  rw [t3 _ (add_one_mem hz), hp z hz,
    per_int (f := P) (c := 0) (fun z hz => by rw [F.ac.period z hz, add_zero]) (t2 hz),
    t3 z hz];
  ring
end Filled

/--
**A6b.** A map `G` of a filled disk that has a lift `g₀` near the filled-in set has a global lift;
it has a degree `d` in the strips.
-/
theorem lift_filled {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
    {U₁ 𝒦₁ K₁ : Set ℂ} {h₁ : ℝ} {P₁ : ℂ → ℂ} {D₁ K₁' : Set ℂ} {ρ₁ E₁ G g₀ : ℂ → ℂ}
    {N : Set ℂ} (F : Filled U 𝒦 K h P D K' ρ E) (F₁ : Filled U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁)
    (hG : DifferentiableOn ℂ G D₁) (hGm : MapsTo G (D₁ \ K₁') (U \ 𝒦)) (hN : IsOpen N)
    (hKN : K₁' ⊆ N) (hg : DifferentiableOn ℂ g₀ N) (hgm : MapsTo g₀ N D)
    (hge : ∀ z ∈ N, ρ (g₀ z) = G z) :
    ∃ Gl : ℂ → ℂ,
      DifferentiableOn ℂ Gl D₁ ∧
        MapsTo Gl D₁ D ∧
          (∀ z ∈ D₁, ρ (Gl z) = G z) ∧
            (∃ N', N' ⊆ N ∧ IsOpen N' ∧ K₁' ⊆ N' ∧ EqOn Gl g₀ N') ∧
              ∃ (T : ℂ → ℂ) (d : ℤ),
                DifferentiableOn ℂ T (S h₁) ∧
                  MapsTo T (S h₁) (S h) ∧
                    (∀ z ∈ S h₁, Gl (E₁ z) = E (T z)) ∧ ∀ z ∈ S h₁, T (z + 1) = T z + d :=
  by
  obtain ⟨t, ht, ht'⟩ := F₁.e_low N hN hKN
  have hs : ∀ z ∈ S (min h₁ t), z ∈ S h₁ ∧ E₁ z ∈ N := fun z hz => by
    rw [← S_im] at hz
    exact ⟨hz.1, ht' z hz.1 hz.2⟩
  obtain ⟨T, d, t1, t2, t3, t4, t5⟩ :=
    F.lift_strip (c := fun z => G (E₁ z)) (l₀ := fun z => g₀ (E₁ z)) F₁.ac.h_pos ht
      (hG.comp F₁.e_holo fun z hz => (F₁.e_maps hz).1) (fun z hz => hGm (F₁.e_maps hz))
      (fun z hz => by simp only [F₁.e_per z hz])
      (hg.continuousOn.comp (F₁.e_holo.continuousOn.mono fun z hz => (hs z hz).1)
        fun z hz => (hs z hz).2)
      (fun z hz => hgm (hs z hz).2) (fun z hz => hge _ (hs z hz).2)
      (fun z hz => by simp only [F₁.e_per z (hs z hz).1])
  have hdesc : ∀ z ∈ S h₁, ∀ w ∈ S h₁, E₁ z = E₁ w → E (T z) = E (T w) := fun z hz w hw e =>
    by
    obtain ⟨n, rfl⟩ := F₁.e_inj z hz w hw e
    have := per_int (f := T) (c := (d : ℂ)) t5 hz n
    rw [this, show T z + (n : ℂ) * d = T z + ((n * d : ℤ) : ℂ) by push_cast; ring,
      F.e_int (t2 hz)]
  obtain ⟨g, g1, g2, g3⟩ :=
    glue (X := D₁) F₁.e_holo (fun z hz => F₁.e_deriv hz) (fun z hz => (F₁.e_maps hz).2)
      (fun x hx hx' => F₁.e_onto' hx hx') (F.e_holo.comp t1 t2) hdesc hN hKN hg t4
      (F₁.e_near ht)
  have key : ∀ x ∈ D₁, g x ∈ D ∧ ρ (g x) = G x := fun x hx =>
    by
    by_cases hxK : x ∈ K₁'
    · obtain ⟨N', n1, -, n3, n4⟩ := g3
      rw [n4 (n3 hxK)]; exact ⟨hgm (hKN hxK), hge _ (hKN hxK)⟩
    · obtain ⟨z, hz, rfl⟩ := F₁.e_onto' hx hxK
      rw [g2 z hz]; exact ⟨(F.e_maps (t2 hz)).1, t3 z hz⟩
  exact
    ⟨g, g1, fun x hx => (key x hx).1, fun x hx => (key x hx).2, g3, T, d, t1, t2, g2, t5⟩

/-- **A6c.** A disk that meets `𝒦` only in `K` lifts injectively to the filled cover. -/
theorem lift_disk {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
    {O : Set ℂ} (F : Filled U 𝒦 K h P D K' ρ E) (hO : IsOpen O) (hc : IsConnected O)
    (hb : Bornology.IsBounded O) (hH : Hull O) (hKO : K ⊆ O) (hOU : O ⊆ U)
    (hOK : O ∩ 𝒦 = K) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g O ∧
        MapsTo g O D ∧ InjOn g O ∧ (∀ x ∈ O, ρ (g x) = x) ∧ MapsTo g K K' :=
  by
  obtain ⟨h₁, P₁, -, A⟩ :=
    Pw.exists_annular_family hO hc hb (ι := Unit) (K := fun _ => K) (fun _ => F.k_cpt)
      (fun _ => F.k_conn) (fun _ => F.k_full) (fun _ => F.k_nt)
      (fun i j hij => absurd rfl hij) (fun _ => hKO) ()
  rw [iUnion_const] at A
  have hinj := ann hO hc hb hH hKO F.k_cpt F.k_conn F.k_full F.k_nt A
  obtain ⟨N, n1, n2, n3, n4⟩ := F.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv n1 (F.holo.mono n3) n4
  have hKN : K ⊆ ρ '' N := by rw [← F.img]; exact image_mono n2
  obtain ⟨t, ht, ht'⟩ := A.low _ s1 hKN
  have hs : ∀ z ∈ S (min h₁ t), z ∈ S h₁ ∧ P₁ z ∈ ρ '' N := fun z hz => by
    rw [← S_im] at hz; exact ⟨hz.1, ht' z hz.1 hz.2⟩
  obtain ⟨T, d, t1, t2, t3, t4, t5⟩ :=
    F.lift_strip (c := P₁) (l₀ := fun z => σ (P₁ z)) A.h_pos ht A.diff
      (fun z hz => ⟨hOU (A.maps hz).1, fun h1 => (A.maps hz).2 (hOK ▸ ⟨(A.maps hz).1, h1⟩)⟩)
      A.period
      (s2.continuousOn.comp (A.diff.continuousOn.mono fun z hz => (hs z hz).1) fun z hz =>
        (hs z hz).2)
      (fun z hz => n3 (s3 (hs z hz).2)) (fun z hz => s4 _ (hs z hz).2)
      (fun z hz => by simp only [A.period z (hs z hz).1])
  have hdesc : ∀ z ∈ S h₁, ∀ w ∈ S h₁, P₁ z = P₁ w → E (T z) = E (T w) := fun z hz w hw e =>
    by
    obtain ⟨n, rfl⟩ := hinj z hz w hw e
    have := per_int (f := T) (c := (d : ℂ)) t5 hz n
    rw [this, show T z + (n : ℂ) * d = T z + ((n * d : ℤ) : ℂ) by push_cast; ring,
      F.e_int (t2 hz)]
  obtain ⟨g, g1, g2, g3⟩ :=
    glue (X := O) A.diff A.deriv_ne (fun z hz => (A.maps hz).2)
      (fun x hx hx' => A.surj x ⟨hx, hx'⟩) (F.e_holo.comp t1 t2) hdesc s1 hKN s2 t4
      (A.onto t ht)
  have hgK : ∀ x ∈ K, g x = σ x := fun x hx => by
    obtain ⟨N', -, -, n3', n4'⟩ := g3
    exact n4' (n3' hx)
  have key : ∀ x ∈ O, g x ∈ D ∧ ρ (g x) = x := fun x hx =>
    by
    by_cases hxK : x ∈ K
    · rw [hgK x hxK]; exact ⟨n3 (s3 (hKN hxK)), s4 _ (hKN hxK)⟩
    · obtain ⟨z, hz, rfl⟩ := A.surj x ⟨hx, hxK⟩
      rw [g2 z hz]; exact ⟨(F.e_maps (t2 hz)).1, t3 z hz⟩
  refine
    ⟨g, g1, fun x hx => (key x hx).1, fun x hx y hy e => by
      rw [← (key x hx).2, e, (key y hy).2], fun x hx => (key x hx).2, fun x hx => ?_⟩
  rw [← F.pre];
  exact ⟨(key x (hKO hx)).1, by rw [mem_preimage, (key x (hKO hx)).2]; exact F.k_sub hx⟩

end MLC.Fl
