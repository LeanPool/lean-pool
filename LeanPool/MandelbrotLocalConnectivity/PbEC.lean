/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbEB
public import LeanPool.MandelbrotLocalConnectivity.PbCD

/-!
# Tools for the pull-back argument (`Tun.PullBack`), XX: distortion of the map outside `K`

Proof: `notes-review/PullBack-proof.md`, section 5, (a) and (b). **`sq_F`**: at every point of
`SBar₁ ∖ K₁` the map `F` satisfies `SQ` on `SBar₁`, with one constant. Near each point, `F` is `M`
between two holomorphic maps, or this holds on each side of a ray.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- the derivative of an iterate -/
lemma iter_deriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℕ) {z : ℂ}
    (h : ∀ j < m, deriv g (g^[j] z) ≠ 0) : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt g^[m] d z := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, hasDerivAt_id z⟩
  | succ m ih =>
    obtain ⟨d, hd, h1⟩ := ih fun j hj => h j (by omega)
    rw [Function.iterate_succ']
    exact ⟨_, mul_ne_zero (h m (by omega)) hd, (hg _).hasDerivAt.comp z h1⟩

section
variable {n : ℕ} {t t' : ℝ} {c y y' : ℂ}

/-- the closure of `L` -/
lemma cl_lc (A : SD c n y t t' y') {v : ℂ} (h : v ∈ closure (Lc c n y' t t')) :
    v ∈ Lc c n y' t t' ∨
      v ∈ ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n) :=
  by
  by_contra! h1
  have h2 :=
    mem_connectedComponentIn (F :=
      (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n))ᶜ) h1.2
  have ho :=
    (((A.X.ry_closed A.l₃).union (A.X.ry_closed A.l₄)).isOpen_compl).connectedComponentIn
      (x := v)
  obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ ho h2
  exact h1.1 (by
        rw [Lc, Sec, connectedComponentIn_eq w2, ← connectedComponentIn_eq w1] at *
        exact h2)

/-- the rays of the first pair are away from `L` -/
lemma pair_off (A : SD c n y t t' y') {θ u : ℝ} (hθ : θ = t ∨ θ = t')
    (hu : 0 < u) : Rb c θ u ∉ closure (Lc c n y' t t') := fun h =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have hy' := A.land_K A.l₃
  have e : Rb c θ u ∈ ry (Rb c) y t ∪ ry (Rb c) y t' := by
    rcases hθ with rfl | rfl;
    exacts [Or.inl (Or.inr ⟨u, hu, rfl⟩), Or.inr (Or.inr ⟨u, hu, rfl⟩)]
  rcases cl_lc A h with h1 | h1
  · exact disjoint_left.1 (lc_pair A) h1 e
  · have key : ∀ θ', θ' ∈ Ioo t t' → Rb c θ u ∉ ry (Rb c) y' θ' :=
      fun θ' h2 h3 =>
      by
      obtain ⟨k, hk⟩ := A.X.ray_mem_ry hy' hu h3
      rcases hθ with rfl | rfl
      · have :=
          int_abs (k := k) (by linarith [h2.1, h2.2]) (by linarith [h2.1, h2.2])
        rw [this, Int.cast_zero, add_zero] at hk; linarith [h2.1]
      · have :=
          int_abs (k := k) (by linarith [h2.1, h2.2]) (by linarith [h2.1, h2.2])
        rw [this, Int.cast_zero, add_zero] at hk; linarith [h2.2]
    exact
      h1.elim (key _ ⟨by linarith, by linarith⟩)
        (key _ ⟨by linarith, by linarith⟩)

/-- `f_c^n` maps the four rays to the rays of the first pair -/
lemma four_ang (A : SD c n y t t' y') {θ u : ℝ} (hθ : θ ∈ A4 n t t') (hu : 0 < u) :
    ∃ θ', (θ' = t ∨ θ' = t') ∧ (f c)^[n] (Rb c θ u) = Rb c θ' (2 ^ n * u) :=
  by
  have p0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hu' : 0 < 2 ^ n * u := by positivity
  obtain ⟨m, hm⟩ := A.C.per; obtain ⟨m', hm'⟩ := A.C.per'
  rw [A.X.step_iter _ _ _ hu]
  rcases hθ with rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, by rw [hm, A.X.add _ _ hu']⟩
  · exact ⟨_, Or.inr rfl, by rw [hm', A.X.add _ _ hu']⟩
  · exact
      ⟨t', Or.inr rfl, by
        rw [show 2 ^ n * (t + (t' - t) / 2 ^ n) = t' + m by
            rw [mul_add, hm, mul_div_cancel₀ _ p0]; ring,
          A.X.add _ _ hu']⟩
  · exact
      ⟨t, Or.inl rfl, by
        rw [show 2 ^ n * (t' - (t' - t) / 2 ^ n) = t + m' by
            rw [mul_sub, hm', mul_div_cancel₀ _ p0]; ring,
          A.X.add _ _ hu']⟩

/-- a ray meets all small circles about its points -/
lemma ray_circ {r : ℝ → ℝ → ℂ} {θ u : ℝ} (hc : ContinuousOn (r θ) (Ioi 0)) (hu : 0 < u)
    (hi : ∀ v, 0 < v → r θ v = r θ u → v = u) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ v, 0 < v ∧ dist (r θ v) (r θ u) = ρ :=
  by
  have h1 : 0 < dist (r θ (u + 1)) (r θ u) :=
    dist_pos.2 fun e => by have := hi _ (by linarith) e; linarith
  filter_upwards [Ioo_mem_nhdsGT h1] with ρ hρ
  have h2 : ContinuousOn (fun v => dist (r θ v) (r θ u)) (Icc u (u + 1)) :=
    by
    have h3 : ContinuousOn (r θ) (Icc u (u + 1)) :=
      hc.mono fun v hv => mem_Ioi.2 (hu.trans_le hv.1)
    exact continuous_dist.comp_continuousOn (h3.prodMk continuousOn_const)
  obtain ⟨v, hv, e⟩ :=
    intermediate_value_Icc (by linarith) h2
      (show ρ ∈ Icc _ _ from ⟨by simp only [dist_self]; exact hρ.1.le, hρ.2.le⟩)
  exact ⟨v, hu.trans_le hv.1, e⟩

end

namespace Act
variable {n : ℕ} {t t' : ℝ} {c y₀ y y' : ℂ} {K : Set ℂ} {Φ b : ℂ → ℂ} {ε : ℝ} {N : Set ℂ}
  {α : ℂ} {U' U : Set ℂ} {e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ}
  (A : Act n t t' c y₀ y y' K Φ b ε N α U' U e ψ₀ N₀ H)
include A

/-- the orbit of a point of the closed region avoids `0` -/
lemma orb0 {w : ℂ} (hw : w ∈ closure (Sec' (Rb c) n y y' t t') \ K) {i : ℕ} (hi : i < n) :
    (f c)^[i] w ≠ 0 := fun h =>
  by
  have h0 : (0 : ℂ) ∈ fill c := zero_fill A.X.hc
  have hf : w ∈ fill c := fill_pre (j := i) (by rw [h]; exact h0)
  have hS : w ∈ Sec' (Rb c) n y y' t t' :=
    by
    refine (A.X.clos' hw.1).resolve_right fun h1 => hw.2 ?_
    rcases h1 with (h1 | h1) | h1 | h1
    · rw [A.X.A.X.mem_K_ry hf h1]; exact A.X.hy
    · rw [A.X.A.X.mem_K_ry hf h1]; exact A.X.hy
    · rw [A.X.A.X.mem_K_ry hf h1]; exact A.X.hy'
    · rw [A.X.A.X.mem_K_ry hf h1]; exact A.X.hy'
  rcases Nat.lt_or_ge (i + 1) n with h1 | h1
  · exact A.X.orb_ne0 h1 hS h
  · have e1 : (f c)^[n] w = c := by
      rw [show n = i + 1 by omega, Function.iterate_succ_apply', h]; simp [f]
    exact hw.2 ((A.K_step hw.1).1 (by rw [e1]; exact A.val))

lemma dn {w : ℂ} (hw : w ∈ closure (Sec' (Rb c) n y y' t t') \ K) {i : ℕ} (hi : i ≤ n) :
    deriv (f c)^[i] w ≠ 0 :=
  Pseudo.deriv_iter_ne c _ _ fun _ hj => A.orb0 hw (hj.trans_le hi)

/-- near a point of `SBar ∖ LBar` all points of `SBar` are in `SBar'` -/
lemma near_D {v : ℂ} (hv : v ∉ closure (Lc c n y' t t')) :
    ∀ᶠ a in 𝓝 v, a ∈ closure (Sec (Rb c) y t t') → a ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with a ha h
  exact (clos_dec A.X.A h).resolve_right fun h1 => ha (subset_closure h1)

/-- near a point whose orbit avoids `LBar`, the points of `SBar` stay in `SBar'` -/
lemma near_iter {v : ℂ} (m : ℕ)
    (hv : ∀ j < m, ((f c)^[n])^[j] v ∉ closure (Lc c n y' t t')) :
    ∀ᶠ a in 𝓝 v,
      a ∈ closure (Sec (Rb c) y t t') →
        (∀ j < m, ((f c)^[n])^[j] a ∈ closure (Sec' (Rb c) n y y' t t')) ∧
          ((f c)^[n])^[m] a ∈ closure (Sec (Rb c) y t t') :=
  by
  induction m with
  | zero => exact .of_forall fun a ha => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ha⟩
  | succ m ih =>
    have hc : Continuous ((f c)^[n])^[m] := (f_cont c n).iterate m
    filter_upwards [ih fun j hj => hv j (by omega),
      hc.continuousAt.eventually (A.near_D (hv m (by omega)))] with a h1 h2 ha
    obtain ⟨h3, h4⟩ := h1 ha
    have h5 := h2 h4
    refine ⟨fun j hj => ?_, by rw [Function.iterate_succ_apply']; exact (A.X.clos_two h5).2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    exacts [h3 j h, h5]

/-- the orbit stays outside `K` -/
lemma iter_K {m : ℕ} {a : ℂ} (ha : a ∉ K)
    (h : ∀ j < m, ((f c)^[n])^[j] a ∈ closure (Sec' (Rb c) n y y' t t')) :
    ∀ j ≤ m, ((f c)^[n])^[j] a ∉ K := fun j => by
  induction j with
  | zero => exact fun _ => ha
  | succ j ih =>
    intro hj h1
    rw [Function.iterate_succ_apply'] at h1
    exact ih (by omega) ((A.K_step (h j (by omega))).1 h1)

/-- the orbit of a point of a ray of the first pair -/
lemma pair_iter {θ : ℝ} (hθ : θ = t ∨ θ = t') (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ θ', (θ' = t ∨ θ' = t') ∧ ((f c)^[n])^[m] (Rb c θ u) = Rb c θ' ((2 ^ n) ^ m * u) := by
  induction m with
  | zero => exact ⟨θ, hθ, by simp⟩
  | succ m ih =>
    obtain ⟨θ', h1, h2⟩ := ih
    obtain ⟨θ'', h3, h4⟩ :=
      four_ang A.X.A (θ := θ') (u := (2 ^ n) ^ m * u) (by rcases h1 with rfl | rfl <;> simp)
        (by positivity)
    exact ⟨θ'', h3, by rw [Function.iterate_succ_apply', h2, h4]; congr 1; ring⟩

end Act

section
variable {n : ℕ} {t t' : ℝ} {y₀ : ℂ} {c₁ y₁ y₁' : ℂ} {K₁ : Set ℂ} {Φ₁ b₁ : ℂ → ℂ} {ε₁ : ℝ}
  {N₁ : Set ℂ} {α₁ : ℂ} {U₁' U₁ : Set ℂ} {e₁ : ℂ} {ψ₁ : ℂ → ℂ} {N₁₀ : Set ℂ} {H₁ : ℝ}
  {c₂ y₂ y₂' : ℂ} {K₂ : Set ℂ} {Φ₂ b₂ : ℂ → ℂ} {ε₂ : ℝ} {N₂ : Set ℂ} {α₂ : ℂ}
  {U₂' U₂ : Set ℂ} {e₂ : ℂ} {ψ₂ : ℂ → ℂ} {N₂₀ : Set ℂ} {H₂ : ℝ}
  (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
  (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂) {F : ℂ → ℂ}
  (T : Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F)
include A₁ A₂ T

omit A₂ in
/-- the conjugacy along an orbit -/
lemma iter_conj {m : ℕ} {a : ℂ} (ha : a ∉ K₁)
    (h : ∀ j < m, ((f c₁)^[n])^[j] a ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) :
    ∀ j ≤ m, F (((f c₁)^[n])^[j] a) = ((f c₂)^[n])^[j] (F a) := fun j => by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      T.conj _ (h j (by omega)) (A₁.iter_K ha h j (by omega)), ih (by omega)]

/-- **composition along an orbit** -/
lemma sq_iter {S : Set ℂ} (hS : S ⊆ closure (Sec (Rb c₁) y₁ t t')) {z : ℂ} (hz : z ∈ S)
    (hzK : z ∉ K₁) {m : ℕ}
    (h :
      ∀ᶠ a in 𝓝 z,
        a ∈ S →
          (∀ j < m, ((f c₁)^[n])^[j] a ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) ∧
            ((f c₁)^[n])^[m] a ∈ closure (Sec (Rb c₁) y₁ t t'))
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (hF : SQ F (closure (Sec (Rb c₁) y₁ t t')) (((f c₁)^[n])^[m] z) (4 * l) H) :
    SQ F S z l (4 * H) := by
  have h0 := (h.self_of_nhds hz).1
  have i0 := A₁.iter_K hzK h0
  have j0 := iter_conj A₁ T hzK h0
  obtain ⟨d, hd, hd'⟩ :=
    iter_deriv (Pseudo.f_iter_diff c₁ n) m fun j hj => A₁.dn ⟨h0 j hj, i0 j hj.le⟩ le_rfl
  obtain ⟨e, he, he'⟩ :=
    iter_deriv (Pseudo.f_iter_diff c₂ n) m (z := F z) fun j hj =>
      by
      rw [← j0 j hj.le]
      exact
        A₂.dn
          ⟨T.maps' _ (h0 j hj) (i0 j hj.le),
            by
            have h1 : ((f c₁)^[n])^[j] z ∈ closure (Sec (Rb c₁) y₁ t t') :=
              (A₁.X.clos_two (h0 j hj)).1
            exact (T.maps ⟨h1, i0 j hj.le⟩).2⟩
          le_rfl
  refine SQ.shot hd' hd he' he ?_ (j0 m le_rfl).symm ?_ hl hH hF
  · have h1 : ∀ᶠ a in 𝓝 z, a ∈ K₁ᶜ := A₁.cpt.isClosed.isOpen_compl.mem_nhds hzK
    refine (T.cont z ⟨hS hz, hzK⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with a h2 h3 using
      ⟨hS h2, h3⟩
  · filter_upwards [h, A₁.cpt.isClosed.isOpen_compl.mem_nhds hzK] with a h1 h2 ha
    obtain ⟨h3, h4⟩ := h1 ha
    exact ⟨h4, (iter_conj A₁ T h2 h3 m le_rfl).symm⟩

variable {M : ℂ ≃ₜ ℂ} {δ : ℝ} (hδ : 0 < δ) (hMF : EqOn F M (Lc c₁ n y₁' t t'))
  (far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u)
  (ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → M (Rb c₁ θ u) = Rb c₂ θ u)
  (Ffar :
    ∀ θ u,
      δ < u → Rb c₁ θ u ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁ → F (Rb c₁ θ u) = Rb c₂ θ u)
include hδ hMF far ray Ffar

/-- **The distortion of `F` outside `K`** -/
theorem sq_F {HM : ℝ} (hM : Gehr.MQc univ M HM) {l : ℝ} (hl : 1 ≤ l) : ∃ H, 0 ≤ H ∧ ∀ z ∈ closure
    (Sec (Rb c₁) y₁ t t') \ K₁, SQ F (closure (Sec (Rb c₁) y₁ t t')) z l H := by
  obtain ⟨Q, hQ, hM⟩ := sq_of_mqc HM (4 * (4 * l))
  have hl0 : 0 < l := by linarith
  have hM : ∀ z S, SQ M S z (4 * (4 * l)) Q := fun z S => hM univ M ‹_› z (mem_univ z) S
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A₁.X.A
  -- large potentials
  have big : ∀ v ∈ closure (Sec (Rb c₁) y₁ t t') \ K₁, δ < Gr c₁ v → SQ F (closure (Sec (Rb c₁)
      y₁ t t')) v (4 * (4 * l)) Q := fun v hv hv1 => by
    have e : ∀ a ∈ closure (Sec (Rb c₁) y₁ t t'), δ < Gr c₁ a → F a = M a := fun a ha h1 => by
      have h2 : a ∉ fill c₁ := fun h2 => by rw [A₁.X.A.X.gK _ h2] at h1; linarith
      obtain ⟨θ, hθ, u, hu, rfl⟩ := box_pt A₁.X.A ha h2
      rw [A₁.X.A.X.gr _ _ hu] at h1
      rw [far _ _ h1, Ffar _ _ h1 ⟨ha, fun h => h2 (A₁.X.fil h)⟩]
    refine (hM v _).congr (by positivity) ?_ (e v hv.1 hv1)
    filter_upwards [(isOpen_lt continuous_const A₁.X.A.X.gc).mem_nhds hv1] with a h1 h2 using e a
        h2 h1
  -- the rays of the first pair
  have pr : ∀ θ, (θ = t ∨ θ = t') → ∀ u, 0 < u → ∃ m, (∀ j < m, ((f c₁)^[n])^[j] (Rb c₁ θ u)
      ∉ closure (Lc c₁ n y₁' t t')) ∧ SQ F (closure (Sec (Rb c₁) y₁ t t')) (((f c₁)^[n])^[m]
      (Rb c₁ θ u)) (4 * (4 * l)) Q := fun θ hθ u hu => by
    have h3 : Tendsto (fun m : ℕ => (2 ^ n : ℝ) ^ m * u) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_two
        A₁.X.A.C.hn.ne')).atTop_mul_const hu
    obtain ⟨m, hm⟩ := (h3.eventually_gt_atTop δ).exists
    refine ⟨m, fun j _ => ?_, ?_⟩
    · obtain ⟨θ', h1, h2⟩ := A₁.pair_iter hθ j hu
      rw [h2]; exact pair_off A₁.X.A h1 (by positivity)
    · obtain ⟨θ', h1, h2⟩ := A₁.pair_iter hθ m hu
      have h4 : 0 < (2 ^ n : ℝ) ^ m * u := by positivity
      rw [h2]
      refine big _ ⟨sec_box A₁.X.A (by rcases h1 with rfl | rfl; exacts [⟨le_rfl, n2.le⟩, ⟨n2.le,
          le_rfl⟩]) h4, fun h => A₁.X.A.X.esc _ _ h4 (A₁.X.fil h)⟩ ?_
      rw [A₁.X.A.X.gr _ _ h4]; exact hm
  -- the rays of the second pair
  have pr' : ∀ θ, (θ = t + (t' - t) / 2 ^ n ∨ θ = t' - (t' - t) / 2 ^ n) → ∀ u, 0 < u → SQ F
      (closure (Sec (Rb c₁) y₁ t t')) (Rb c₁ θ u) (4 * l) (4 * Q * (4 * Q)) := fun θ hθ u hu => by
    have hθ4 : θ ∈ A4 n t t' := by rcases hθ with rfl | rfl <;> simp
    have hrD : ∀ v, 0 < v → Rb c₁ θ v ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t') := fun v hv => by
      rcases hθ with rfl | rfl
      · exact lclos A₁.X.A ⟨by linarith, le_rfl⟩ hv
      · exact rclos A₁.X.A ⟨le_rfl, by linarith⟩ hv
    have hrK : ∀ v, 0 < v → Rb c₁ θ v ∉ K₁ := fun v hv h => A₁.X.A.X.esc _ _ hv (A₁.X.fil h)
    obtain ⟨θ', h1, h2⟩ := four_ang A₁.X.A hθ4 hu
    obtain ⟨m, h3, h4⟩ := pr θ' h1 _ (show 0 < 2 ^ n * u by positivity)
    have s1 : SQ F (closure (Sec' (Rb c₁) n y₁ y₁' t t')) (Rb c₁ θ u) (4 * l) (4 * Q) := by
      refine sq_iter A₁ A₂ T (m := m + 1) (fun a ha => (A₁.X.clos_two ha).1) (hrD u hu) (hrK u hu)
          ?_ (by positivity) hQ (by rw [Function.iterate_succ_apply, h2]; exact h4)
      have h5 := A₁.near_iter m h3
      rw [← h2] at h5
      filter_upwards [(f_cont c₁ n).continuousAt.eventually h5] with a h6 ha
      obtain ⟨h7, h8⟩ := h6 (A₁.X.clos_two ha).2
      refine ⟨fun j hj => ?_, by rw [Function.iterate_succ_apply]; exact h8⟩
      rcases j with _ | j
      · exact ha
      · rw [Function.iterate_succ_apply]; exact h7 j (by omega)
    have s2 : SQ F (Lc c₁ n y₁' t t' ∪ Rb c₁ θ '' Ioi 0) (Rb c₁ θ u) (4 * l) (4 * Q) := by
      have e : ∀ a ∈ Lc c₁ n y₁' t t' ∪ Rb c₁ θ '' Ioi 0, F a = M a := by
        rintro a (ha | ⟨v, hv, rfl⟩)
        · exact hMF ha
        · rw [T.ray θ hθ4 v hv, ray θ hθ4 v hv]
      exact (((hM _ _).slack (by linarith)).congr (by positivity) (.of_forall e) (e _ (Or.inr ⟨u,
          hu, rfl⟩))).le (by linarith)
    have s3 : SQ F (⋃ i : Bool, if i then closure (Sec' (Rb c₁) n y₁ y₁' t t') else Lc c₁ n y₁' t
        t' ∪ Rb c₁ θ '' Ioi 0) (Rb c₁ θ u) (4 * l) (4 * Q * (4 * Q)) := by
      refine SQ.anchor (fun i => by cases i <;> simpa) (by linarith) (by positivity) ?_
      filter_upwards [ray_circ (r := Rb c₁) (θ := θ) (A₁.X.A.X.cray θ) hu fun v hv h =>
          ((A₁.X.A.X.inj _ _ _ _ hv hu).1 h).1] with ρ hρ
      obtain ⟨v, hv, h6⟩ := hρ
      exact ⟨_, h6, fun i => by cases i; exacts [Or.inr ⟨v, hv, rfl⟩, hrD v hv]⟩
    refine s3.mono fun a ha => mem_iUnion.2 ?_
    rcases clos_dec A₁.X.A ha with h | h
    exacts [⟨true, h⟩, ⟨false, Or.inl h⟩]
  refine ⟨4 * (4 * Q * (4 * Q) + Q), by positivity, fun z hz => ?_⟩
  classical
  have hex : ∃ m, ((f c₁)^[n])^[m] z ∈ closure (Lc c₁ n y₁' t t') ∨ δ < Gr c₁ (((f c₁)^[n])^[m] z)
      := by
    obtain ⟨m, -, h⟩ := A₁.esc hz δ
    exact ⟨m, h.imp (fun h => subset_closure h) id⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ j < Nat.find hex, ((f c₁)^[n])^[j] z ∉ closure (Lc c₁ n y₁' t t') :=
      fun j hj h => Nat.find_min hex hj (Or.inl h)
  set m := Nat.find hex with hm
  have h3 := A₁.near_iter m h2
  obtain ⟨h4, h5⟩ := h3.self_of_nhds hz.1
  have h6 := A₁.iter_K hz.2 h4 m le_rfl
  refine sq_iter A₁ A₂ T Subset.rfl hz.1 hz.2 h3 hl0 (by positivity) ?_
  have hQQ : 0 ≤ 4 * Q * (4 * Q) := by positivity
  rcases h1 with h1 | h1
  · rcases cl_lc A₁.X.A h1 with h7 | h7
    · refine (((hM _ _).slack (by linarith)).congr (by positivity) ?_ (hMF h7)).le (by linarith)
      filter_upwards [(lc_op A₁.X.A).mem_nhds h7] with a h8 _ using hMF h8
    · rcases h7 with (h7 | ⟨u, hu, h7⟩) | h7 | ⟨u, hu, h7⟩
      · exact absurd (h7 ▸ A₁.X.hy') h6
      · rw [← h7]; exact (pr' _ (Or.inl rfl) u hu).le (by linarith)
      · exact absurd (h7 ▸ A₁.X.hy') h6
      · rw [← h7]; exact (pr' _ (Or.inr rfl) u hu).le (by linarith)
  · exact ((big _ ⟨h5, h6⟩ h1).slack (by linarith)).le (by linarith)

end
end MLC.Pb
