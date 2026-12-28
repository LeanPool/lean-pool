/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbCC
public import LeanPool.MandelbrotLocalConnectivity.PbX

/-!
# Pullback estimates XVII

The map outside `K` for maps of the copies.

Proof: `notes-review/PullBack-proof.md`, section 3.
* `Act.K_iff`, `Act.esc`, `Act.exists_hv`: the hypotheses of `Gl` hold;
* `gl_of`: the data `Gl` from a homeomorphism `M` that matches the rays;
* `exists_mt`: **the map `F : SBar₁ ∖ K₁ → SBar₂ ∖ K₂` and its inverse**, with all properties in
  `Mt`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- the four angles -/
abbrev A4 (n : ℕ) (t t' : ℝ) : Set ℝ := {t, t', t + (t' - t) / 2 ^ n, t' - (t' - t) / 2 ^ n}

namespace Act
variable {n : ℕ} {t t' : ℝ} {c y₀ y y' : ℂ} {K : Set ℂ} {Φ b : ℂ → ℂ} {ε : ℝ} {N : Set ℂ}
  {α : ℂ} {U' U : Set ℂ} {e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ}
  (A : Act n t t' c y₀ y y' K Φ b ε N α U' U e ψ₀ N₀ H)
include A

lemma K_iff {z : ℂ} :
    z ∈ K ↔ z ∈ fill c ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' (Rb c) n y y' t t') :=
  by rw [A.K_eq, A.D.Kf]; rfl

omit A in
lemma fill_pre {j : ℕ} {z : ℂ} (h : (f c)^[j] z ∈ fill c) : z ∈ fill c := by
  have h1 := Gr_fill h
  rw [Gr_iter] at h1
  by_contra h2
  exact (Gr_pos h2).ne' ((mul_eq_zero.1 h1).resolve_left (by positivity))

lemma K_step {z : ℂ} (hz : z ∈ closure (Sec' (Rb c) n y y' t t')) : (f c)^[n] z ∈ K ↔ z ∈ K := by
  rw [A.K_iff, A.K_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fill_pre h1, fun k => ?_⟩
    rcases k with _ | k
    · exact hz
    · exact h2 k
  · rintro ⟨h1, h2⟩
    exact ⟨A.X.A.X.mem_iter h1 n, fun k => h2 (k + 1)⟩

/-- the orbit of a point outside `K` enters `L`, or has a large potential -/
lemma esc {z : ℂ} (hz : z ∈ closure (Sec (Rb c) y t t') \ K) (δ : ℝ) :
    ∃ m : ℕ,
      (∀ k < m, ((f c)^[n])^[k] z ∈ closure (Sec' (Rb c) n y y' t t')) ∧
        (((f c)^[n])^[m] z ∈ Lc c n y' t t' ∨ δ < Gr c (((f c)^[n])^[m] z)) :=
  by
  classical
  by_cases h : ∃ m, ((f c)^[n])^[m] z ∉ closure (Sec' (Rb c) n y y' t t')
  · refine ⟨Nat.find h, fun k hk => not_not.1 (Nat.find_min h hk), Or.inl ?_⟩
    have h1 := Nat.find_spec h
    refine (clos_dec A.X.A ?_).resolve_left h1
    rcases hm : Nat.find h with _ | m
    · exact hz.1
    · rw [Function.iterate_succ_apply']
      exact (A.X.clos_two (not_not.1 (Nat.find_min h (m := m) (by omega)))).2
  · push Not at h
    have h1 : z ∉ fill c := fun h1 => hz.2 (A.K_iff.2 ⟨h1, h⟩)
    have h2 : 0 < Gr c z := Gr_pos h1
    have h3 : Tendsto (fun m : ℕ => (2 ^ n : ℝ) ^ m * Gr c z) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt
            (one_lt_pow₀ one_lt_two A.X.A.C.hn.ne')).atTop_mul_const
        h2
    obtain ⟨m, hm⟩ := (h3.eventually_gt_atTop δ).exists
    refine ⟨m, fun k _ => h k, Or.inr ?_⟩
    rw [← Function.iterate_mul, Gr_iter, pow_mul]; exact hm

lemma exists_hv : ∃ h, Hv c n y t t' y' K h := by
  refine A.X.exists_hv A.cpt.isClosed ?_ A.val fun z hz => A.K_step hz
  have h1 := McL.QE.full A.D.ql (f_cont c n) (Pseudo.isOpenMap_iter c n)
  rw [← A.K_eq] at h1
  exact Sides.full_iff A.cpt h1

lemma L_K : Disjoint (Lc c n y' t t') K := (lc_clos' A.X.A).mono_right A.X.cl

end Act

section
variable {n : ℕ} {t t' : ℝ} {y₀ : ℂ} {c₁ y₁ y₁' : ℂ} {K₁ : Set ℂ} {Φ₁ b₁ : ℂ → ℂ} {ε₁ : ℝ}
  {N₁ : Set ℂ} {α₁ : ℂ} {U₁' U₁ : Set ℂ} {e₁ : ℂ} {ψ₁ : ℂ → ℂ} {N₁₀ : Set ℂ} {H₁ : ℝ}
  {c₂ y₂ y₂' : ℂ} {K₂ : Set ℂ} {Φ₂ b₂ : ℂ → ℂ} {ε₂ : ℝ} {N₂ : Set ℂ} {α₂ : ℂ}
  {U₂' U₂ : Set ℂ} {e₂ : ℂ} {ψ₂ : ℂ → ℂ} {N₂₀ : Set ℂ} {H₂ : ℝ}

/-- a homeomorphism that matches a ray matches the landing points -/
lemma land_tr {M : ℂ ≃ₜ ℂ} {θ : ℝ} {x₁ x₂ : ℂ} (h₁ : Ld (Rb c₁) θ x₁) (h₂ : Ld (Rb c₂) θ x₂)
    (h : ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u) : M x₁ = x₂ :=
  by
  refine tendsto_nhds_unique ((M.continuous.tendsto _).comp h₁) (Tendsto.congr' ?_ h₂)
  filter_upwards [self_mem_nhdsWithin] with u hu using (h u hu).symm

lemma ry_tr {M : ℂ ≃ₜ ℂ} {θ : ℝ} {x₁ x₂ : ℂ} (h₁ : Ld (Rb c₁) θ x₁) (h₂ : Ld (Rb c₂) θ x₂)
    (h : ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u) {z : ℂ} (hz : M z ∈ ry (Rb c₂) x₂ θ) :
    z ∈ ry (Rb c₁) x₁ θ := by
  rcases hz with hz | ⟨u, hu, hz⟩
  · left; exact M.injective (by rw [hz, land_tr h₁ h₂ h])
  · right; exact ⟨u, hu, M.injective (by rw [← hz]; exact h u hu)⟩

/-- `M` maps the region `L₁` into `L₂` -/
lemma maps_L (A₁ : SD c₁ n y₁ t t' y₁') (A₂ : SD c₂ n y₂ t t' y₂') {M : ℂ ≃ₜ ℂ} {δ : ℝ}
    (hδ : 0 < δ) (far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u)
    (ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u) :
    MapsTo M (Lc c₁ n y₁' t t') (Lc c₂ n y₂' t t') := fun z hz =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A₁
  have hx :
    ((t + (t' - t) / 2 ^ n) + (t' - (t' - t) / 2 ^ n)) / 2 ∈
      Ioo (t + (t' - t) / 2 ^ n) (t' - (t' - t) / 2 ^ n) :=
    ⟨by linarith, by linarith⟩
  have p1 : 0 < δ + 1 := by linarith
  have h1 := mem_lc A₁ hx p1
  have h2 := mem_lc A₂ hx p1
  have h3 := mem_lc A₂ hx one_pos
  have h4 :
    ∀ w ∈ Lc c₁ n y₁' t t',
      w ∉ ry (Rb c₁) y₁' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c₁) y₁' (t' - (t' - t) / 2 ^ n) :=
    fun w hw => connectedComponentIn_subset _ _ hw
  refine
    comp_sub (C := M '' Lc c₁ n y₁' t t') (connectedComponentIn_subset _ _ h3)
      (isPreconnected_connectedComponentIn.image _ M.continuous.continuousOn) ?_
      ⟨_, h1, far _ _ (by linarith)⟩ h2 (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩ (h | h)
  · exact h4 w hw (Or.inl (ry_tr A₁.l₃ A₂.l₃ (ray _ (by simp)) h))
  · exact h4 w hw (Or.inr (ry_tr A₁.l₄ A₂.l₄ (ray _ (by simp)) h))

/-- **The data for the map outside `K`** -/
theorem gl_of (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
    (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂)
    {h₁ h₂ : Bool → ℂ → ℂ} (V₁ : Hv c₁ n y₁ t t' y₁' K₁ h₁) (V₂ : Hv c₂ n y₂ t t' y₂' K₂ h₂)
    {M : ℂ ≃ₜ ℂ} {δ : ℝ} (hδ : 0 < δ) (far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u)
    (ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u) :
    Gl c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ h₁ h₂ M δ
    where
  A₁ := A₁.X.A
  A₂ := A₂.X.A
  V₁ := V₁
  V₂ := V₂
  fil₁ := A₁.X.fil
  fil₂ := A₂.X.fil
  four₁ := fun _ hz => A₁.X.clos' hz
  yK := A₁.X.hy
  yK' := A₁.X.hy'
  LK₁ := A₁.L_K
  LK₂ := A₂.L_K
  esc := fun _ hz δ => A₁.esc hz δ
  pos := hδ
  cont := M.continuous
  far := far
  ray := ray
  mapsL := maps_L A₁.X.A A₂.X.A hδ far ray

/-- the two maps are inverse to each other -/
lemma inv_of {h₁ h₂ : Bool → ℂ → ℂ} {M M' F F' : ℂ → ℂ} {δ : ℝ}
    (G : Gl c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ h₁ h₂ M δ) (hM : ∀ z, M' (M z) = z)
    (f1 :
      MapsTo F (closure (Sec (Rb c₁) y₁ t t') \ K₁) (closure (Sec (Rb c₂) y₂ t t') \ K₂))
    (f2 : EqOn F M (Lc c₁ n y₁' t t'))
    (f3 : ∀ i, ∀ w ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, F (h₁ i w) = h₂ i (F w))
    (f4 :
      ∀ θ u,
        δ < u → Rb c₁ θ u ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁ → F (Rb c₁ θ u) = Rb c₂ θ u)
    (g2 : EqOn F' M' (Lc c₂ n y₂' t t'))
    (g3 : ∀ i, ∀ w ∈ closure (Sec (Rb c₂) y₂ t t') \ K₂, F' (h₂ i w) = h₁ i (F' w))
    (g4 :
      ∀ θ u,
        δ < u →
          Rb c₂ θ u ∈ closure (Sec (Rb c₂) y₂ t t') \ K₂ → F' (Rb c₂ θ u) = Rb c₁ θ u) :
    ∀ z ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, F' (F z) = z := fun z hz =>
  by
  obtain ⟨k, hk⟩ := G.Qm_ex hz
  induction k generalizing z with
  | zero =>
    rcases G.Qm_zero hk with h | ⟨θ, hθ, u, hu, rfl⟩
    · rw [f2 h, g2 (G.mapsL h), hM]
    · rw [f4 θ u hu hz, g4 θ u hu (G.box₂ hθ (G.pos.trans hu))]
  | succ k ih =>
    rcases hk with hk | hk
    · exact ih z hz hk
    · obtain ⟨i, hi⟩ := G.V₁.dec z hk.1
      have h1 := G.V₁.img z hk.1
      rw [hi, f3 i _ h1, g3 i _ (f1 h1), ih _ h1 hk.2]

/-- `Mt` from the properties of the maps -/
lemma mt_of {h₁ h₂ : Bool → ℂ → ℂ} {M F F' : ℂ → ℂ} {δ : ℝ}
    (G : Gl c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ h₁ h₂ M δ)
    (f0 : ContinuousOn F (closure (Sec (Rb c₁) y₁ t t') \ K₁))
    (f1 :
      MapsTo F (closure (Sec (Rb c₁) y₁ t t') \ K₁) (closure (Sec (Rb c₂) y₂ t t') \ K₂))
    (f2 : EqOn F M (Lc c₁ n y₁' t t'))
    (f3 : ∀ i, ∀ w ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, F (h₁ i w) = h₂ i (F w))
    (f5 : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → F (Rb c₁ θ u) = Rb c₂ θ u)
    (g0 : ContinuousOn F' (closure (Sec (Rb c₂) y₂ t t') \ K₂))
    (g1 :
      MapsTo F' (closure (Sec (Rb c₂) y₂ t t') \ K₂) (closure (Sec (Rb c₁) y₁ t t') \ K₁))
    (g4 :
      ∀ θ u,
        δ < u → Rb c₂ θ u ∈ closure (Sec (Rb c₂) y₂ t t') \ K₂ → F' (Rb c₂ θ u) = Rb c₁ θ u)
    (h : ∀ z ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, F' (F z) = z) :
    Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F :=
  by
  have key :
    ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
      z ∉ K₁ →
        F z ∈ closure (Sec' (Rb c₂) n y₂ y₂' t t') ∧ F ((f c₁)^[n] z) = (f c₂)^[n] (F z) :=
    fun z hz hzK => by
    obtain ⟨i, hi⟩ := G.V₁.dec z ⟨hz, hzK⟩
    have h1 := G.V₁.img z ⟨hz, hzK⟩
    have h2 : F z = h₂ i (F ((f c₁)^[n] z)) := by conv_lhs => rw [hi, f3 i _ h1]
    rw [h2, G.V₂.inv i _ (f1 h1)]
    exact ⟨(G.V₂.mem i _ (f1 h1)).1, rfl⟩
  refine
    ⟨f0, f1, fun z hz hzK => (key z hz hzK).1, fun z hz => by rw [f2 hz]; exact G.mapsL hz,
      fun z hz hzK => (key z hz hzK).2, f5, fun O hO hKO => ?_⟩
  set C := closure (Sec (Rb c₂) y₂ t t') ∩ Oᶜ ∩ {z | Gr c₂ z ≤ δ} with hC
  have cC : IsCompact C :=
    (McL.le_cpt c₂ δ).inter_left (isClosed_closure.inter hO.isClosed_compl)
  have hCB : C ⊆ closure (Sec (Rb c₂) y₂ t t') \ K₂ := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (hKO h)⟩
  have cC' : IsClosed (F' '' C) := (cC.image_of_continuousOn (g0.mono hCB)).isClosed
  refine
    ⟨(F' '' C)ᶜ ∩ {z | Gr c₁ z < δ},
      cC'.isOpen_compl.inter (isOpen_lt G.A₁.X.gc continuous_const), fun z hz =>
      ⟨?_, by rw [mem_ofPred_eq, G.A₁.X.gK z (G.fil₁ hz)]; exact G.pos⟩, fun z hz hzS hzK =>
      ?_⟩
  · rintro ⟨w, hw, rfl⟩; exact (g1 (hCB hw)).2 hz
  · by_contra hO'
    have h1 := f1 ⟨hzS, hzK⟩
    have h2 := h z ⟨hzS, hzK⟩
    by_cases h3 : Gr c₂ (F z) ≤ δ
    · exact hz.1 ⟨F z, ⟨⟨h1.1, hO'⟩, h3⟩, h2⟩
    · have h3 := not_le.1 h3
      have h4 : F z ∉ fill c₂ := fun h4 => by
        rw [G.A₂.X.gK _ h4] at h3
        exact absurd h3 (not_lt.2 G.pos.le)
      obtain ⟨θ, hθ, u, hu, e⟩ := box_pt G.A₂ h1.1 h4
      rw [e, G.A₂.X.gr _ _ hu] at h3
      rw [e, g4 θ u h3 (G.box₂ hθ hu)] at h2
      have h5 : Gr c₁ z < δ := hz.2
      rw [← h2, G.A₁.X.gr _ _ hu] at h5
      exact absurd h3 (not_lt.2 h5.le)

/-- **The map outside `K`, and its inverse.** -/
theorem exists_mt (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
    (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂) {M : ℂ ≃ₜ ℂ}
    {δ : ℝ} (hδ : 0 < δ) (far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u)
    (ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u) :
    ∃ F F' : ℂ → ℂ,
      Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F ∧
        Mt c₂ c₁ n y₂ y₁ t t' y₂' y₁' K₂ K₁ F' ∧
          (∀ z ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, F' (F z) = z) ∧
            (∀ z ∈ closure (Sec (Rb c₂) y₂ t t') \ K₂, F (F' z) = z) ∧
              EqOn F M (Lc c₁ n y₁' t t') ∧
                EqOn F' M.symm (Lc c₂ n y₂' t t') ∧
                  (∀ θ u,
                      δ < u →
                        Rb c₁ θ u ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁ →
                          F (Rb c₁ θ u) = Rb c₂ θ u) ∧
                    ∀ θ u,
                      δ < u →
                        Rb c₂ θ u ∈ closure (Sec (Rb c₂) y₂ t t') \ K₂ →
                          F' (Rb c₂ θ u) = Rb c₁ θ u :=
  by
  obtain ⟨h₁, V₁⟩ := A₁.exists_hv
  obtain ⟨h₂, V₂⟩ := A₂.exists_hv
  have G₁ := gl_of A₁ A₂ V₁ V₂ hδ far ray
  have G₂ :=
    gl_of (M := M.symm) A₂ A₁ V₂ V₁ hδ
      (fun θ u hu => by rw [← far θ u hu, M.symm_apply_apply]) fun θ hθ u hu => by
      rw [← ray θ hθ u hu, M.symm_apply_apply]
  obtain ⟨F, f0, f1, f2, f3, f4, f5⟩ := G₁.exists_F
  obtain ⟨F', g0, g1, g2, g3, g4, g5⟩ := G₂.exists_F
  have i1 := inv_of G₁ M.symm_apply_apply f1 f2 f3 f4 g2 g3 g4
  have i2 := inv_of G₂ M.apply_symm_apply g1 g2 g3 g4 f2 f3 f4
  exact
    ⟨F, F', mt_of G₁ f0 f1 f2 f3 f5 g0 g1 g4 i1, mt_of G₂ g0 g1 g2 g3 g5 f0 f1 f4 i2, i1,
      i2, f2, g2, f4, g4⟩

end
end MLC.Pb
