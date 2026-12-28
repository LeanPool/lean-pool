/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdC

/-! # The comparison map (package B12), IV: normalization at the punctures

`Mt`: near the puncture number `i` the map `F` is a quasiconformal homeomorphism in the
coordinates, and its lift takes the lifted disk `E` into the lifted disk `E'`.
`step`: then `F` can be changed in the disk and in the disk of the image so that it is `w ↦ w` for
`|w| ≤ 1` and its lift takes `E ζ` to `E' ζ`.
`normal`: the same at finitely many punctures. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd

variable {B B' X X' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

/-- the map near one puncture -/
def Mt (r : ℝ) (e e' E E' F T : ℂ → ℂ) : Prop :=
  ∃ Δ : ℂ ≃ₜ ℂ,
    Qc Δ ∧
      Δ 0 = 0 ∧
        ∃ δ > 0,
          δ ≤ r ∧
            (∀ w, w ≠ 0 → ‖w‖ < δ → ‖Δ w‖ < r ∧ F (e w) = e' (Δ w)) ∧
              ∀ ζ ∈ Lh δ, ∃ ξ ∈ Lh r, T (E ζ) = E' ξ

lemma Fam.path {r₁ : ℝ} {s : ℝ → ℂ → ℂ} (h : Fam r r₁ s) {w : ℂ} (hw : w ≠ 0) :
    ContinuousOn (fun t => s t w) (Icc 0 1) :=
  h.cont.comp (f := fun t : ℝ => (t, w)) (by fun_prop) fun t ht => ⟨ht, hw⟩

lemma ez_ne {ζ : ℂ} : exp ζ ≠ 0 := exp_ne_zero ζ

theorem step {D D' : Set ℂ} {co co' e e' E E' : ℂ → ℂ} (h : Cv B X p) (h' : Cv B' X' p')
    (hX : IsOpen X) (hX' : IsOpen X') (hr : 1 < r) (P : Ed X r D co e) (P' : Ed X' r D' co' e')
    (hE : Lf B p r e E) (hE' : Lf B' p' r e' E') {F : ℂ ≃ₜ ℂ} {T : ℂ → ℂ} (hF : Qc F)
        (hT : Lft B B' p p' F T) (hM : Mt r e e' E E' F T) :
    ∃ (F₁ : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ), Qc F₁ ∧ Lft B B' p p' F₁ T₁ ∧ (∀ z ∉ D, F z ∉ D' → F₁ z = F z)
        ∧ (∀ u ∈ B, p u ∉ D → F (p u) ∉ D' → T₁ u = T u) ∧ ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E ζ) =
        E' ζ := by
  obtain ⟨Δ, hΔ, h0, δ, hδ, hδr, m1, m2⟩ := hM
  obtain ⟨r₁, hr1, hr2⟩ := exists_between hr
  have hr10 : 0 < r₁ := by linarith
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨S, S', s1, s1', s2, s2', s3, s3', s4⟩ := match_loc hΔ h0 one_pos hr1 hδ
  obtain ⟨G, g1, g2, g3⟩ := P.loc S s1 s2 r₁ hr2 s3
  obtain ⟨G', g1', g2', g3'⟩ := P'.loc S' s1' s2' r₁ hr2 s3'
  have A := alex_fam s2 hr10 hr2 s3
  have A' := alex_fam s2' hr10 hr2 s3'
  obtain ⟨V, v1, v2, v3⟩ := mover h hX P A (G := G) (fun z hz => by rw [alex_one]; exact g2 z hz) g3
  obtain ⟨V', v1', v2', v3'⟩ := mover h' hX' P' A' (G := G') (fun z hz => by
      rw [alex_one]; exact g2' z hz) g3'
  have hL1 : ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → ζ ∈ Lh r := fun ζ hζ => lt_of_le_of_lt hζ hr
  -- the lift before the twist
  have hT2 := (v1.comp hT).comp v1'
  have key : ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → ∃ ξ : ℂ, exp ξ = exp ζ ∧ V' (T (V (E ζ))) = E' ξ :=
      fun ζ hζ => by
    obtain ⟨c, c1, c2, c3⟩ := log_path (γ := fun t => Alex S t (exp ζ)) (A.path ez_ne)
        (fun t ht => A.ne t ht _ ez_ne) i0 (A.zero _ ez_ne).symm
    have c4 := c3 1 i1
    rw [alex_one] at c4
    obtain ⟨a1, a2⟩ := s4 _ hζ
    obtain ⟨ξ, x1, x2⟩ := m2 (c 1) (by change ‖exp (c 1)‖ < δ; rw [c4]; exact a1)
    have hcr : c 1 ∈ Lh r := by change ‖exp (c 1)‖ < r; rw [c4]; exact a1.trans_le hδr
    have hS0 : S (exp ζ) ≠ 0 := by rw [← c4]; exact ez_ne
    have hΔ0 : Δ (S (exp ζ)) ≠ 0 := fun hh => hS0 (Δ.injective (hh.trans h0.symm))
    obtain ⟨b1, b2⟩ := m1 _ hS0 a1
    have x3 : exp ξ = Δ (S (exp ζ)) := by
      have q1 : e' (exp ξ) = e' (Δ (S (exp ζ))) := by rw [← hE'.eq ξ x1, ← x2, hT.eq _ (hE.maps _
          hcr), hE.eq _ hcr, c4, b2]
      rw [← P'.co_e _ ez_ne x1, q1, P'.co_e _ hΔ0 b1]
    obtain ⟨c', c1', c2', c3'⟩ := log_path (γ := fun t => Alex S' t (exp ξ)) (A'.path ez_ne)
        (fun t ht => A'.ne t ht _ ez_ne) i0 (A'.zero _ ez_ne).symm
    refine ⟨c' 1, by rw [c3' 1 i1, alex_one, x3, a2], ?_⟩
    rw [v3 E hE ζ (hL1 ζ hζ) c c1 c2 c3, x2, v3' E' hE' ξ x1 c' c1' c2' c3']
  -- the number of turns
  obtain ⟨n, hn⟩ : ∃ n : ℤ, V' (T (V (E 0))) = E' (0 + n * (2 * π * I)) := by
    obtain ⟨ξ, h1, h2⟩ := key 0 (by simp)
    obtain ⟨n, h3⟩ := exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [h2, h3]⟩
  have ep : ∀ ζ : ℂ, exp (ζ + n * (2 * π * I)) = exp ζ := fun ζ => by rw [exp_add,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hconv : Convex ℝ {ζ : ℂ | ‖exp ζ‖ ≤ 1} := by
    have : {ζ : ℂ | ‖exp ζ‖ ≤ 1} = Complex.reLm ⁻¹' Iic 0 := by ext ζ; simp [norm_exp]
    rw [this]; exact (convex_Iic (0 : ℝ)).linear_preimage _
  have hcE : ContinuousOn E {ζ : ℂ | ‖exp ζ‖ ≤ 1} := hE.cont.mono hL1
  have turn : ∀ ζ ∈ {ζ : ℂ | ‖exp ζ‖ ≤ 1}, V' (T (V (E ζ))) = E' (ζ + n * (2 * π * I)) := by
    refine h'.uniq hconv.isPreconnected (hT2.cont.comp hcE fun ζ hζ => hE.maps ζ (hL1 ζ hζ))
        (hE'.cont.comp (f := fun ζ : ℂ => ζ + n * (2 * π * I)) (by fun_prop) fun ζ hζ => ?_)
      (fun ζ hζ => hT2.maps (hE.maps ζ (hL1 ζ hζ))) (fun ζ hζ => ?_) (t₀ := 0) (by simp) hn
    · change ‖exp (ζ + n * (2 * π * I))‖ < r; rw [ep]; exact hL1 ζ hζ
    · obtain ⟨ξ, h1, h2⟩ := key ζ hζ
      have h3 : ζ + n * (2 * π * I) ∈ Lh r := by
        change ‖exp (ζ + n * (2 * π * I))‖ < r
        rw [ep]
        exact hL1 ζ hζ
      have h4 : ξ ∈ Lh r := by change ‖exp ξ‖ < r; rw [h1]; exact hL1 ζ hζ
      rw [h2, hE'.eq _ h4, hE'.eq _ h3, h1, ep]
  -- the twist
  set κ : ℝ := -(2 * π * n) with hκ
  have W := tw_fam hr1 hr2 κ
  obtain ⟨H, k1, k2, k3⟩ := P'.loc (Tw r₁ κ) (tw_qc hr1 κ) (by simp [Tw, tw]) r₁ hr2 (fun w hw =>
      by simp [Tw, tw, ctf_high hr1 hw])
  obtain ⟨U, u1, u2, u3⟩ := mover h' hX' P' W (G := H) (fun z hz => by rw [one_mul]; exact k2 z hz)
    k3
  refine ⟨((G.trans F).trans G').trans H, fun u => U (V' (T (V u))), ((g1.trans hF).trans
      g1').trans k1, hT2.comp u1, fun z hz hz' => ?_, fun u hu hz hz' => ?_, fun ζ hζ => ?_⟩
  · simp only [Homeomorph.trans_apply]; rw [g3 z hz, g3' _ hz', k3 _ hz']
  · have h1 := hT.eq u hu
    change U (V' (T (V u))) = T u
    rw [v2 u hu hz, v2' _ (hT.maps hu) (by rw [h1]; exact hz'), u2 _ (hT.maps hu)
        (by rw [h1]; exact hz')]
  · change U (V' (T (V (E ζ)))) = E' ζ
    rw [turn ζ hζ]
    have h3 : ζ + n * (2 * π * I) ∈ Lh r := by
      change ‖exp (ζ + n * (2 * π * I))‖ < r
      rw [ep]
      exact hL1 ζ hζ
    have := u3 E' hE' _ h3 (fun t => ζ + n * (2 * π * I) + (t * κ : ℝ) * I) (by fun_prop)
        (by simp) (fun t ht => by
      rw [ep, tw, ctf_low hr1 hζ, mul_one, exp_add, ep])
    rw [this]; congr 1; rw [hκ]; push_cast; ring

/-- **normalization at finitely many punctures** -/
theorem normal {ι : Type*} [Finite ι] {D D' : ι → Set ℂ} {co co' e e' E E' : ι → ℂ → ℂ}
    (h : Cv B X p) (h' : Cv B' X' p') (hX : IsOpen X) (hX' : IsOpen X') (hr : 1 < r)
    (P : ∀ i, Ed X r (D i) (co i) (e i)) (P' : ∀ i, Ed X' r (D' i) (co' i) (e' i))
    (dj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (dj' : ∀ i j, i ≠ j → Disjoint (D' i) (D' j))
    (hE : ∀ i, Lf B p r (e i) (E i)) (hE' : ∀ i, Lf B' p' r (e' i) (E' i)) {F : ℂ ≃ₜ ℂ}
    {T : ℂ → ℂ} (hF : Qc F) (hT : Lft B B' p p' F T)
    (hM : ∀ i, Mt r (e i) (e' i) (E i) (E' i) F T) :
    ∃ (H : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ),
      Qc H ∧
        Lft B B' p p' H T₁ ∧
          (∀ z, (∀ i, z ∉ D i ∧ F z ∉ D' i) → H z = F z) ∧
            (∀ u ∈ B, (∀ i, p u ∉ D i ∧ F (p u) ∉ D' i) → T₁ u = T u) ∧
              ∀ i, ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E i ζ) = E' i ζ :=
  by
  classical
  have := Fintype.ofFinite ι
  have key :
    ∀ s : Finset ι,
      ∃ (H : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ),
        Qc H ∧
          Lft B B' p p' H T₁ ∧
            (∀ z, (∀ i, z ∉ D i ∧ F z ∉ D' i) → H z = F z) ∧
              (∀ u ∈ B, (∀ i, p u ∉ D i ∧ F (p u) ∉ D' i) → T₁ u = T u) ∧
                (∀ i ∈ s, ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E i ζ) = E' i ζ) ∧
                  ∀ i ∉ s, Mt r (e i) (e' i) (E i) (E' i) H T₁ :=
    fun s => by
    induction s using Finset.induction_on with
    | empty =>
      exact
        ⟨F, T, hF, hT, fun _ _ => rfl, fun _ _ _ => rfl, fun i hi =>
          absurd hi (Finset.notMem_empty i), fun i _ => hM i⟩
    | insert j s hj ih =>
      obtain ⟨H, T₁, a1, a2, a3, a4, a5, a6⟩ := ih
      obtain ⟨H₂, T₂, b1, b2, b3, b4, b5⟩ :=
        step h h' hX hX' hr (P j) (P' j) (hE j) (hE' j) a1 a2 (a6 j hj)
      refine
        ⟨H₂, T₂, b1, b2, fun z hz => ?_, fun u hu hz => ?_, fun i hi ζ hζ => ?_, fun i hi =>
          ?_⟩
      · have h1 := a3 z hz
        rw [b3 z (hz j).1 (by rw [h1]; exact (hz j).2), h1]
      · rw [b4 u hu (hz j).1 (by rw [a3 _ hz]; exact (hz j).2), a4 u hu hz]
      · rcases eq_or_ne i j with rfl | hij
        · exact b5 ζ hζ
        · have h1 := a5 i ((Finset.mem_insert.1 hi).resolve_left hij) ζ hζ
          have hl : ζ ∈ Lh r := lt_of_le_of_lt hζ hr
          have hm := (hE i).maps ζ hl
          have h2 : p (E i ζ) ∈ D i := by rw [(hE i).eq ζ hl]; exact (P i).e_m _ ez_ne hl
          have h3 : H (p (E i ζ)) ∈ D' i := by
            rw [← a2.eq _ hm, h1, (hE' i).eq ζ hl]
            exact (P' i).e_m _ ez_ne hl
          rw [b4 _ hm (disjoint_left.1 (dj i j hij) h2) (disjoint_left.1 (dj' i j hij) h3),
            h1]
      · obtain ⟨hij, his⟩ := not_or.1 (fun h1 => hi (Finset.mem_insert.2 h1))
        obtain ⟨Δ, c1, c2, δ, c3, c4, c5, c6⟩ := a6 i his
        have hD : ∀ w, w ≠ 0 → ‖w‖ < δ → e i w ∈ D i ∧ H (e i w) ∈ D' i := fun w h0 hw => by
          obtain ⟨d1, d2⟩ := c5 w h0 hw
          refine ⟨(P i).e_m w h0 (hw.trans_le c4), ?_⟩
          rw [d2]; exact (P' i).e_m _ (fun h1 => h0 (Δ.injective (h1.trans c2.symm))) d1
        refine ⟨Δ, c1, c2, δ, c3, c4, fun w h0 hw => ?_, fun ζ hζ => ?_⟩
        · obtain ⟨d1, d2⟩ := c5 w h0 hw
          obtain ⟨d3, d4⟩ := hD w h0 hw
          exact
            ⟨d1, by
              rw [b3 _ (disjoint_left.1 (dj i j hij) d3) (disjoint_left.1 (dj' i j hij) d4),
                d2]⟩
        · have hl : ζ ∈ Lh r := lt_of_lt_of_le hζ c4
          obtain ⟨d3, d4⟩ := hD (exp ζ) ez_ne hζ
          have e1 := (hE i).eq ζ hl
          rw [b4 _ ((hE i).maps ζ hl) (by rw [e1]; exact disjoint_left.1 (dj i j hij) d3)
              (by rw [e1]; exact disjoint_left.1 (dj' i j hij) d4)]
          exact c6 ζ hζ
  obtain ⟨H, T₁, a1, a2, a3, a4, a5, -⟩ := key Finset.univ
  exact ⟨H, T₁, a1, a2, a3, a4, fun i => a5 i (Finset.mem_univ i)⟩

end MLC.Rd
