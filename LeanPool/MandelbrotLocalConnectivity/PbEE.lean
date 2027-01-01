/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbCD

/-! # Tools for the pull-back argument (`Tun.PullBack`), XXII: the map `H₀`

Proof: `notes-review/PullBack-proof.md`, section 5. `H₀ = f₂^i ∘ Fh ∘ (f₁^i|SBar')⁻¹` on
`f₁^i(SBar'₁)`, `0 ≤ i < n`, and `H₀ = M` elsewhere.
* `Hh`: what is needed of the map `Fh` of the closed sector; `Hh.H0`: the map;
* `Hh.H0_cl`, `Hh.H0_M`: its values; `Hh.H0_cont`: it is continuous; `Hh.H0_inv`: the maps for
  `Fh` and for its inverse are inverse to each other;
* `Hh.H0_conj`: `H₀ f₁ = f₂ H₀` on the union of the sets `f₁^i(SBar'₁)`. -/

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

/-- the union of the open sectors -/
def Uo (c : ℂ) (n : ℕ) (y y' : ℂ) (t t' : ℝ) : Set ℂ :=
  {x | ∃ i < n, ∃ z ∈ Sec' (Rb c) n y y' t t', (f c)^[i] z = x}

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

lemma piece_open (i : ℕ) : IsOpen ((f c)^[i] '' Sec' (Rb c) n y y' t t') :=
  Pseudo.isOpenMap_iter c i _ X.sec'_open

omit X in
lemma piece_closed (i : ℕ) {C : Set ℂ} (hC : IsClosed C) : IsClosed ((f c)^[i] '' C) :=
  (proper_iter c i).isClosedMap _ hC

lemma uo_open : IsOpen (Uo c n y y' t t') := by
  have : Uo c n y y' t t' = ⋃ i ∈ Iio n, (f c)^[i] '' Sec' (Rb c) n y y' t t' := by
    ext x; simp only [Uo, mem_ofPred_eq, mem_iUnion, mem_image, mem_Iio, exists_prop]
  rw [this]; exact isOpen_biUnion fun i _ => X.piece_open i

/-- `f^i` is injective on the closed region -/
lemma inj_i {i : ℕ} (hi : i < n) : InjOn (f c)^[i] (closure (Sec' (Rb c) n y y' t t')) :=
  fun a ha b hb h =>
  X.clos_inj ha hb
    (by
      rw [show n - 1 = (n - 1 - i) + i by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, h])

omit X in
lemma disj4 {z : ℂ} (hz : z ∈ G4 c n y y' t t') : z ∉ Sec' (Rb c) n y y' t t' := fun h =>
  (connectedComponentIn_subset _ _ h : z ∈ (_ : Set ℂ)ᶜ) hz

/-- the images of the four rays are outside the open sectors -/
lemma four_uo {z : ℂ} (hz : z ∈ G4 c n y y' t t') {i : ℕ} (hi : i < n) :
    (f c)^[i] z ∉ Uo c n y y' t t' :=
  by
  rintro ⟨j, hj, w, hw, e⟩
  have hzc := four_clos X.A hz
  rcases eq_or_ne i j with rfl | hij
  · have h1 := X.inj_i hi (subset_closure hw) hzc e
    exact disj4 hz (h1 ▸ hw)
  · have hd :
      Disjoint ((f c)^[i] '' Sec' (Rb c) n y y' t t')
        ((f c)^[j] '' Sec' (Rb c) n y y' t t') :=
      by
      rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact X.orb_disj h1 hj ha hb h.symm
      · exact X.orb_disj h1 hi hb ha h
    have h1 : (f c)^[i] z ∈ closure ((f c)^[i] '' Sec' (Rb c) n y y' t t') :=
      image_closure_subset_closure_image (f_cont c i) ⟨z, hzc, rfl⟩
    exact disjoint_left.1 (hd.closure_left (X.piece_open j)) h1 ⟨w, hw, e⟩

/-- `L` is outside the open sectors -/
lemma lc_uo {z : ℂ} (hz : z ∈ Lc c n y' t t') : z ∉ Uo c n y y' t t' := by
  rintro ⟨i, hi, w, hw, rfl⟩
  rcases i with _ | i
  · exact disjoint_left.1 (lc_sec' X.A) hz hw
  · exact X.orb_off i.succ_pos hi hw (lc_sub X.A hz)

end Ctx

/-- the properties of the map of the closed sector -/
structure Hh (c₁ c₂ : ℂ) (n : ℕ) (y₁ y₂ : ℂ) (t t' : ℝ) (y₁' y₂' : ℂ) (M : ℂ → ℂ)
    (Fh : ℂ → ℂ) : Prop where
  cont : ContinuousOn Fh (closure (Sec (Rb c₁) y₁ t t'))
  maps :
    MapsTo Fh (closure (Sec' (Rb c₁) n y₁ y₁' t t')) (closure (Sec' (Rb c₂) n y₂ y₂' t t'))
  conj : ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), Fh ((f c₁)^[n] z) = (f c₂)^[n] (Fh z)
  onL : EqOn Fh M (Lc c₁ n y₁' t t')
  ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → Fh (Rb c₁ θ u) = Rb c₂ θ u
  Mcont : Continuous M
  Mray :
    ∀ θ ∈ A4 n t t', ∀ i : ℕ, ∀ u, 0 < u → M (Rb c₁ (2 ^ i * θ) u) = Rb c₂ (2 ^ i * θ) u

namespace Hh
variable {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
  {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ} {M M' Fh Fh' : ℂ → ℂ}

variable (c₁ c₂ n y₁ t t' y₁' M Fh) in
open Classical in
/-- **the map `H₀`** -/
def H0 (x : ℂ) : ℂ :=
  if h : ∃ q : ℕ × ℂ, q.1 < n ∧ q.2 ∈ Sec' (Rb c₁) n y₁ y₁' t t' ∧ (f c₁)^[q.1] q.2 = x then
    (f c₂)^[h.choose.1] (Fh h.choose.2)
  else M x

local notation "HH" => H0 n t t' c₁ c₂ y₁ y₁' M Fh

variable (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
  (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂) (T : Hh c₁ c₂ n y₁ y₂ t t' y₁' y₂' M Fh)

omit X₁ in
lemma H0_M {x : ℂ} (hx : x ∉ Uo c₁ n y₁ y₁' t t') : HH x = M x := by
  unfold H0
  exact dite_eq_right fun ⟨q, h1, h2, h3⟩ => hx ⟨q.1, h1, q.2, h2, h3⟩

include X₁

lemma H0_S {i : ℕ} (hi : i < n) {z : ℂ} (hz : z ∈ Sec' (Rb c₁) n y₁ y₁' t t') :
    HH ((f c₁)^[i] z) = (f c₂)^[i] (Fh z) :=
  by
  have h :
    ∃ q : ℕ × ℂ,
      q.1 < n ∧ q.2 ∈ Sec' (Rb c₁) n y₁ y₁' t t' ∧ (f c₁)^[q.1] q.2 = (f c₁)^[i] z :=
    ⟨(i, z), hi, hz, rfl⟩
  unfold H0
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have h4 : h.choose.1 = i :=
    by
    rcases lt_trichotomy h.choose.1 i with h5 | h5 | h5
    · exact absurd h3 (X₁.orb_disj h5 hi h2 hz)
    · exact h5
    · exact absurd h3.symm (X₁.orb_disj h5 h1 hz h2)
  rw [h4] at h3 ⊢
  rw [X₁.inj_i hi (subset_closure h2) (subset_closure hz) h3]

include X₂ T

/-- the landing points of the four rays -/
lemma land4 {θ : ℝ} (hθ : θ ∈ A4 n t t') {x₁ x₂ : ℂ} (h₁ : Ld (Rb c₁) θ x₁)
    (h₂ : Ld (Rb c₂) θ x₂) (hx : x₁ ∈ closure (Sec (Rb c₁) y₁ t t')) :
    Fh x₁ = x₂ ∧ ∀ i, M ((f c₁)^[i] x₁) = (f c₂)^[i] x₂ :=
  by
  have hS : ∀ u, 0 < u → Rb c₁ θ u ∈ closure (Sec (Rb c₁) y₁ t t') := fun u hu =>
    by
    obtain ⟨n1, n2, n3, n4, n5⟩ := num X₁.A
    exact
      sec_box X₁.A (by rcases hθ with rfl | rfl | rfl | rfl <;> constructor <;> linarith) hu
  constructor
  · have h3 : Tendsto (fun u => Rb c₁ θ u) (𝓝[>] 0) (𝓝[closure (Sec (Rb c₁) y₁ t t')] x₁) :=
      tendsto_nhdsWithin_iff.2
        ⟨h₁, by filter_upwards [self_mem_nhdsWithin] with u hu using hS u hu⟩
    refine tendsto_nhds_unique ((T.cont x₁ hx).tendsto.comp h3) (Tendsto.congr' ?_ h₂)
    filter_upwards [self_mem_nhdsWithin] with u hu using (T.ray θ hθ u hu).symm
  · intro i
    refine
      tendsto_nhds_unique (((T.Mcont.comp (f_cont c₁ i)).tendsto _).comp h₁)
        (Tendsto.congr' ?_ (((f_cont c₂ i).tendsto _).comp h₂))
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : 0 < u := hu
    simp only [Function.comp]
    rw [X₁.A.X.step_iter _ _ _ hu, X₂.A.X.step_iter _ _ _ hu,
      T.Mray θ hθ i _ (by positivity)]

/-- the values on the four rays -/
lemma four_val {z : ℂ} (hz : z ∈ G4 c₁ n y₁ y₁' t t') :
    Fh z ∈ G4 c₂ n y₂ y₂' t t' ∧ ∀ i, M ((f c₁)^[i] z) = (f c₂)^[i] (Fh z) :=
  by
  have hy : y₁ ∈ closure (Sec (Rb c₁) y₁ t t') := closure_mono X₁.A.sec'_sub X₁.A.y_clos.1
  have hy' : y₁' ∈ closure (Sec (Rb c₁) y₁ t t') := closure_mono X₁.A.sec'_sub X₁.A.y_clos.2
  have key :
    ∀ {θ : ℝ} {x₁ x₂ : ℂ},
      θ ∈ A4 n t t' →
        Ld (Rb c₁) θ x₁ →
          Ld (Rb c₂) θ x₂ →
            x₁ ∈ closure (Sec (Rb c₁) y₁ t t') →
              z ∈ ry (Rb c₁) x₁ θ →
                Fh z ∈ ry (Rb c₂) x₂ θ ∧ ∀ i, M ((f c₁)^[i] z) = (f c₂)^[i] (Fh z) :=
    fun {θ x₁ x₂} h1 h2 h3 h4 h5 =>
    by
    rcases h5 with rfl | ⟨u, hu, rfl⟩
    · obtain ⟨h6, h7⟩ := land4 X₁ X₂ T h1 h2 h3 h4
      exact ⟨Or.inl h6, fun i => by rw [h6]; exact h7 i⟩
    · have hu : 0 < u := hu
      rw [T.ray θ h1 u hu]
      exact
        ⟨Or.inr ⟨u, hu, rfl⟩, fun i => by
          rw [X₁.A.X.step_iter _ _ _ hu, X₂.A.X.step_iter _ _ _ hu,
            T.Mray θ h1 i _ (by positivity)]⟩
  rcases hz with (h | h) | h | h
  · exact (key (by simp) X₁.A.C.land X₂.A.C.land hy h).imp (fun h => Or.inl (Or.inl h)) id
  · exact (key (by simp) X₁.A.C.land' X₂.A.C.land' hy h).imp (fun h => Or.inl (Or.inr h)) id
  · exact (key (by simp) X₁.A.l₃ X₂.A.l₃ hy' h).imp (fun h => Or.inr (Or.inl h)) id
  · exact (key (by simp) X₁.A.l₄ X₂.A.l₄ hy' h).imp (fun h => Or.inr (Or.inr h)) id

/-- **the values on the closed sectors** -/
theorem H0_cl {i : ℕ} (hi : i < n) {z : ℂ} (hz : z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) :
    HH ((f c₁)^[i] z) = (f c₂)^[i] (Fh z) :=
  by
  rcases X₁.clos' hz with h | h
  · exact H0_S X₁ hi h
  · rw [H0_M (X₁.four_uo h hi)]; exact (four_val X₁ X₂ T h).2 i

/-- on the closed sector the map is `Fh` -/
theorem H0_sec {z : ℂ} (hz : z ∈ closure (Sec (Rb c₁) y₁ t t')) : HH z = Fh z := by
  rcases clos_dec X₁.A hz with h | h
  · exact H0_cl X₁ X₂ T (i := 0) X₁.A.C.hn h
  · rw [H0_M (X₁.lc_uo h), T.onL h]

/-- **`H₀ f₁ = f₂ H₀` on the closed sectors** -/
theorem H0_conj {i : ℕ} (hi : i < n) {z : ℂ}
    (hz : z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t')) :
    HH (f c₁ ((f c₁)^[i] z)) = f c₂ (HH ((f c₁)^[i] z)) :=
  by
  rw [H0_cl X₁ X₂ T hi hz, ← Function.iterate_succ_apply' (f c₁), ←
    Function.iterate_succ_apply' (f c₂)]
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · exact H0_cl X₁ X₂ T h hz
  · obtain rfl : n = i + 1 := by omega
    have := H0_sec X₁ X₂ T (X₁.clos_two hz).2
    rw [this, T.conj z hz]

/-- **`H₀` is continuous** -/
theorem H0_cont : Continuous HH :=
  by
  have hP :
    ∀ i, i < n → ContinuousOn HH ((f c₁)^[i] '' closure (Sec' (Rb c₁) n y₁ y₁' t t')) :=
    fun i hi => by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have h1 :
      ContinuousOn (fun z => (f c₂)^[i] (Fh z)) (closure (Sec' (Rb c₁) n y₁ y₁' t t')) :=
      (f_cont c₂ i).comp_continuousOn (T.cont.mono (closure_mono X₁.A.sec'_sub))
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 h1 C hC
    refine
      ⟨(f c₁)^[i] '' (u ∩ closure (Sec' (Rb c₁) n y₁ y₁' t t')),
        Ctx.piece_closed i (hu.inter isClosed_closure), ?_⟩
    rw [← hu']
    ext x; constructor
    · rintro ⟨h2, z, hz, rfl⟩
      rw [mem_preimage, H0_cl X₁ X₂ T hi hz] at h2
      exact ⟨⟨z, ⟨h2, hz⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨⟨z, ⟨h2, hz⟩, rfl⟩, h3⟩
      exact ⟨by rw [mem_preimage, H0_cl X₁ X₂ T hi hz]; exact h2, h3⟩
  let P : Option (Fin n) → Set ℂ := fun o =>
    o.elim (Uo c₁ n y₁ y₁' t t')ᶜ fun i =>
      (f c₁)^[i.val] '' closure (Sec' (Rb c₁) n y₁ y₁' t t')
  refine
    (locallyFinite_of_finite P).continuous (eq_univ_of_forall fun x => ?_) (fun o => ?_)
      fun o => ?_
  · by_cases hx : x ∈ Uo c₁ n y₁ y₁' t t'
    · obtain ⟨i, hi, z, hz, rfl⟩ := hx
      exact mem_iUnion.2 ⟨some ⟨i, hi⟩, ⟨z, subset_closure hz, rfl⟩⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  · rcases o with _ | i
    · exact X₁.uo_open.isClosed_compl
    · exact Ctx.piece_closed _ isClosed_closure
  · rcases o with _ | i
    · exact T.Mcont.continuousOn.congr fun x hx => H0_M hx
    · exact hP i.val i.isLt

end Hh

/-- `M` maps the open sectors to the open sectors -/
theorem Hh.M_piece {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
    {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ} {M M' Fh Fh' : ℂ → ℂ} (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
    (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂) (T : Hh c₁ c₂ n y₁ y₂ t t' y₁' y₂' M Fh)
    (T' : Hh c₂ c₁ n y₂ y₁ t t' y₂' y₁' M' Fh') (hM : ∀ x, M' (M x) = x) {δ : ℝ}
    (far : ∀ θ u, δ < u → M (Rb c₁ θ u) = Rb c₂ θ u) {x : ℂ}
    (hx : x ∈ Uo c₁ n y₁ y₁' t t') : M x ∈ Uo c₂ n y₂ y₂' t t' :=
  by
  obtain ⟨i, hi, z, hz, rfl⟩ := hx
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X₁.A
  obtain ⟨m1, m2, -, -⟩ := Dyn.num X₁.A.C
  have h1 :
    M '' ((f c₁)^[i] '' Sec' (Rb c₁) n y₁ y₁' t t') ⊆
      (f c₂)^[i] '' Sec' (Rb c₂) n y₂ y₂' t t' :=
    by
    refine
      ((isPreconnected_connectedComponentIn.image _ (f_cont c₁ i).continuousOn).image _
            T.Mcont.continuousOn).subset_of_closure_inter_subset
        (X₂.piece_open i) ?_ ?_
    · set v := max δ 0 + 1 with hv
      have hv0 : 0 < v := by positivity
      have hθ : t + (t' - t) / 2 ^ (n + 1) ∈ Ioo t (t + (t' - t) / 2 ^ n) :=
        ⟨by linarith, by linarith⟩
      have h2 : δ < 2 ^ i * v :=
        by
        have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
        nlinarith [le_max_left δ 0]
      refine
        ⟨Rb c₂ (2 ^ i * (t + (t' - t) / 2 ^ (n + 1))) (2 ^ i * v),
          ⟨_, ⟨_, X₁.A.mem_sec' hθ hv0, rfl⟩, ?_⟩,
          ⟨_, X₂.A.mem_sec' hθ hv0, X₂.A.X.step_iter _ _ _ hv0⟩⟩
      rw [X₁.A.X.step_iter _ _ _ hv0, far _ _ h2]
    · rintro _ ⟨h2, _, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨w', hw', e⟩ :=
        closure_minimal (image_mono subset_closure) (Ctx.piece_closed i isClosed_closure) h2
      rcases X₂.clos' hw' with h3 | h3
      · exact ⟨w', h3, e⟩
      · obtain ⟨h4, h5⟩ := four_val X₂ X₁ T' h3
        have h6 := h5 i
        rw [e, hM] at h6
        exact absurd ⟨i, hi, w, hw, h6⟩ (X₁.four_uo h4 hi)
  obtain ⟨w, hw, e⟩ := h1 (mem_image_of_mem M (mem_image_of_mem _ hz))
  exact ⟨i, hi, w, hw, e⟩

/-- **the maps for `Fh` and for its inverse are inverse to each other** -/
theorem Hh.H0_inv {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
    {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ} {M M' Fh Fh' : ℂ → ℂ} (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
    (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂) (T : Hh c₁ c₂ n y₁ y₂ t t' y₁' y₂' M Fh)
    (T' : Hh c₂ c₁ n y₂ y₁ t t' y₂' y₁' M' Fh') (hM : ∀ x, M' (M x) = x)
    (hM' : ∀ x, M (M' x) = x) {δ : ℝ} (far : ∀ θ u, δ < u → M' (Rb c₂ θ u) = Rb c₁ θ u)
    (hF : ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), Fh' (Fh z) = z) (x : ℂ) :
    H0 n t t' c₂ c₁ y₂ y₂' M' Fh' (H0 n t t' c₁ c₂ y₁ y₁' M Fh x) = x :=
  by
  by_cases hx : x ∈ Uo c₁ n y₁ y₁' t t'
  · obtain ⟨i, hi, z, hz, rfl⟩ := hx
    rw [H0_S X₁ hi hz, H0_cl X₂ X₁ T' hi (T.maps (subset_closure hz)),
      hF z (subset_closure hz)]
  · rw [H0_M hx, H0_M (fun h => hx ?_), hM]
    have := M_piece X₂ X₁ T' T hM' far h
    rwa [hM] at this

end MLC.Pb
