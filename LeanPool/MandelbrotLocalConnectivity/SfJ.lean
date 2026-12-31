/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import LeanPool.MandelbrotLocalConnectivity.SfH

/-!
# Two disjoint lines in the plane: the region between them is a strip

* `half_plane`: a domain bounded by one closed line is a half-plane, up to a homeomorphism of the
  plane;
* **`between`**: let `b` be a closed line in the upper half-plane and `V` the region between `ℝ`
  and `b`. Then there is a proper homotopy from `ℝ` to `b` in the closure of `V` (`b` with one of
  its two
  orientations).

Proof of `between`: a vertical segment `σ` joins `ℝ` to `b` in `V`. Each of the two parts of `V ∖
σ` is bounded by one line (a half-line of `ℝ`, `σ`, and a half-line of `b`), so it is a
half-plane; there
the homotopy is a rotation. That the parts are on the right sides is a consequence of the fact
that both sides of a line are adjacent to each of its points.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sf

/-- the upper and the lower half-plane -/
def Hp : Set ℂ := {z | 0 < z.im}
/-- The open lower half-plane. -/
def Hm : Set ℂ := {z | z.im < 0}

lemma Hp_open : IsOpen Hp := isOpen_lt continuous_const continuous_im
lemma Hm_open : IsOpen Hm := isOpen_lt continuous_im continuous_const
lemma Hp_conn : IsPreconnected Hp := (convex_halfSpace_im_gt 0).isPreconnected
lemma Hm_conn : IsPreconnected Hm := (convex_halfSpace_im_lt 0).isPreconnected

lemma real_or (z : ℂ) : z ∈ Hp ∨ z ∈ Hm ∨ z = (z.re : ℂ) := by
  rcases lt_trichotomy z.im 0 with h | h | h
  exacts [.inr (.inl h), .inr (.inr (Complex.ext rfl (by simpa using h))), .inl h]

lemma real_cl_p (x : ℝ) : (x : ℂ) ∈ closure Hp := by
  have : closure Hp = {z | 0 ≤ z.im} := closure_setOfPred_lt_im 0
  rw [this]; simp
lemma real_cl_m (x : ℝ) : (x : ℂ) ∈ closure Hm := by
  have : closure Hm = {z | z.im ≤ 0} := closure_setOfPred_im_lt 0
  rw [this]; simp

/-- complex conjugation -/
noncomputable def cj : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph
lemma cj_real (x : ℝ) : cj x = x := conj_ofReal x
lemma cj_p {z : ℂ} : cj z ∈ Hp ↔ z ∈ Hm := by change 0 < (conj z).im ↔ z.im < 0; simp
lemma cj_m {z : ℂ} : cj z ∈ Hm ↔ z ∈ Hp := by change (conj z).im < 0 ↔ 0 < z.im; simp

/-- a connected set in the union of two disjoint open sets that meets one of them -/
lemma sub_side {S U W : Set ℂ} (hS : IsPreconnected S) (hU : IsOpen U) (hW : IsOpen W)
    (hUW : Disjoint U W) (h : S ⊆ U ∪ W) (hm : (S ∩ U).Nonempty) : S ⊆ U := by
  refine hS.subset_left_of_subset_union hU hW hUW h hm

/-- **One line.** -/
theorem half_plane {ℓ : ℝ → ℂ} (hℓ : IsClosedEmbedding ℓ) {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsConnected V) (hd : Disjoint V (range ℓ)) (hcl : IsClosed (V ∪ range ℓ)) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = ℓ x) ∧ k '' Hp = V :=
  by
  obtain ⟨k₀, hk₀⟩ := line_std hℓ
  have key : ∀ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = ℓ x) → (V ∩ k '' Hp).Nonempty → k '' Hp = V :=
    fun k hk hn =>
    by
    have h1 : k '' Hp ∪ k '' Hm = (range ℓ)ᶜ :=
      by
      ext z
      obtain ⟨w, rfl⟩ := k.surjective z
      rw [← image_union, k.injective.mem_set_image, mem_compl_iff, mem_range]
      constructor
      · rintro h ⟨x, hx⟩
        rw [← hk] at hx
        rw [← k.injective hx] at h
        rcases h with h | h <;> simp [Hp, Hm] at h
      · intro h
        rcases real_or w with h1 | h1 | h1
        exacts [.inl h1, .inr h1, absurd ⟨w.re, by rw [← hk, ← h1]⟩ h]
    have h2 : Disjoint (k '' Hp) (k '' Hm) :=
      (disjoint_image_iff k.injective).2
        (disjoint_left.2 fun z (hz : 0 < z.im) (hz' : z.im < 0) => lt_asymm hz hz')
    have h3 : V ⊆ k '' Hp :=
      sub_side hVc.isPreconnected (k.isOpenMap _ Hp_open) (k.isOpenMap _ Hm_open) h2
        (by rw [h1]; exact hd.subset_compl_right) hn
    refine h3.antisymm' ?_
    refine
      sub_side (Hp_conn.image _ k.continuous.continuousOn) hV hcl.isOpen_compl
        (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_union_left))
        (fun z hz => ?_) (by rwa [inter_comm])
    by_cases hzV : z ∈ V
    · exact .inl hzV
    · refine .inr fun h => h.elim hzV fun h' => ?_
      exact (h1 ▸ (.inl hz : z ∈ k '' Hp ∪ k '' Hm) : z ∈ (range ℓ)ᶜ) h'
  obtain ⟨z, hz⟩ := hVc.nonempty
  have hk : ∀ x : ℝ, k₀.symm x = ℓ x := fun x => by rw [← hk₀, k₀.symm_apply_apply]
  rcases real_or (k₀ z) with h | h | h
  · exact ⟨k₀.symm, hk, key _ hk ⟨z, hz, k₀ z, h, k₀.symm_apply_apply z⟩⟩
  · have hk' : ∀ x : ℝ, (cj.trans k₀.symm) x = ℓ x := fun x => by
      rw [Homeomorph.trans_apply, cj_real, hk]
    refine ⟨cj.trans k₀.symm, hk', key _ hk' ⟨z, hz, cj (k₀ z), cj_p.2 h, ?_⟩⟩
    change k₀.symm (conj (conj (k₀ z))) = z
    rw [conj_conj, k₀.symm_apply_apply]
  · refine absurd ⟨(k₀ z).re, ?_⟩ (disjoint_left.1 hd hz)
    rw [← hk, ← h, k₀.symm_apply_apply]

/-- two closed lines that agree at one point form a closed line -/
lemma concat {f g : ℝ → ℂ} (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) {p : ℝ}
    (hp : f p = g p) (h : ∀ x ≤ p, ∀ y, p < y → f x ≠ g y) :
    IsClosedEmbedding fun x => if x ≤ p then f x else g x :=
  by
  have hc : Continuous fun x => if x ≤ p then f x else g x :=
    Continuous.if_le hf.continuous hg.continuous continuous_id continuous_const fun x hx =>
      by rw [show x = p from hx, hp]
  refine .of_continuous_injective_isClosedMap hc (fun x y e => ?_) fun A hA => ?_
  · by_cases hx : x ≤ p <;> by_cases hy : y ≤ p <;>
      simp only [hx, hy, ite_true, ite_false] at e
    exacts [hf.injective e, absurd e (h x hx y (not_le.1 hy)),
      absurd e.symm (h y hy x (not_le.1 hx)), hg.injective e]
  · have :
      (fun x => if x ≤ p then f x else g x) '' A = f '' (A ∩ Iic p) ∪ g '' (A ∩ Ici p) :=
      by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases h1 : x ≤ p
        · exact .inl ⟨x, ⟨hx, h1⟩, (ite_eq_left h1).symm⟩
        · exact .inr ⟨x, ⟨hx, (not_le.1 h1).le⟩, (ite_eq_right h1).symm⟩
      · rintro (⟨x, ⟨hx, h1⟩, rfl⟩ | ⟨x, ⟨hx, h1⟩, rfl⟩)
        · exact ⟨x, hx, ite_eq_left h1⟩
        · refine ⟨x, hx, ?_⟩
          rcases (show p ≤ x from h1).eq_or_lt with rfl | h2
          · exact (ite_eq_left le_rfl).trans hp
          · exact ite_eq_right (not_le.2 h2)
    rw [this]
    exact
      (hf.isClosedMap _ (hA.inter isClosed_Iic)).union
        (hg.isClosedMap _ (hA.inter isClosed_Ici))

/-- a map on `[0,1] × ℝ` that is large where `|x|` is large is proper -/
lemma proper_growth {f : unitInterval × ℝ → ℂ} (hf : Continuous f)
    (h : ∀ M, ∃ R, ∀ s x, ‖f (s, x)‖ ≤ M → |x| ≤ R) : IsProperMap f :=
  by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := h M
  refine
    (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).of_isClosed_subset
      (hK.isClosed.preimage hf) ?_
  rintro ⟨s, x⟩ hx
  exact ⟨trivial, abs_le.1 (hR s x (hM _ hx))⟩

/-! ## The region between two lines -/

/--
the region `V` between `ℝ` and the line `b`, with a crosscut from `x₀` to `b y₀ = x₀ + i h`
-/
structure Cut (b : ℝ → ℂ) (V : Set ℂ) (x₀ y₀ h : ℝ) : Prop where
  emb : IsClosedEmbedding b
  pos : ∀ x, b x ∈ Hp
  op : IsOpen V
  sub : V ⊆ Hp
  dis : ∀ x, b x ∉ V
  absorb :
    ∀ S,
      IsPreconnected S → (∀ x : ℝ, (x : ℂ) ∉ S) → (∀ x, b x ∉ S) → (S ∩ V).Nonempty → S ⊆ V
  hpos : 0 < h
  hit : b y₀ = x₀ + h * I
  seg : ∀ c : ℝ, 0 < c → c < 1 → (x₀ + c * h * I : ℂ) ∈ V

namespace Cut
variable {b : ℝ → ℂ} {V : Set ℂ} {x₀ y₀ h : ℝ} (Z : Cut b V x₀ y₀ h)

/--
the plane, straightened along the line that comes from `x₀ + δ ∞`, goes through the crosscut and
then along `b` in the direction `ε`
-/
structure Str (b : ℝ → ℂ) (x₀ y₀ h δ ε : ℝ) (k : ℂ ≃ₜ ℂ) : Prop where
  l : ∀ u : ℝ, 0 ≤ u → k ((-1 - u : ℝ) : ℂ) = ((x₀ + δ * u : ℝ) : ℂ)
  r : ∀ u : ℝ, 0 ≤ u → k ((1 + u : ℝ) : ℂ) = b (y₀ + ε * u)
  m : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → k ((2 * c - 1 : ℝ) : ℂ) = x₀ + c * h * I

include Z

lemma ran {δ ε : ℝ} {k : ℂ ≃ₜ ℂ} (K : Str b x₀ y₀ h δ ε k) (x : ℝ) :
    (∃ u : ℝ, 0 ≤ u ∧ k x = ((x₀ + δ * u : ℝ) : ℂ)) ∨
      k x ∈ V ∨ ∃ u, 0 ≤ u ∧ k x = b (y₀ + ε * u) :=
  by
  rcases le_or_gt x (-1) with h1 | h1
  · refine .inl ⟨-1 - x, by linarith, ?_⟩
    rw [← K.l _ (by linarith)]; congr 2; ring
  rcases le_or_gt 1 x with h2 | h2
  · refine .inr (.inr ⟨x - 1, by linarith, ?_⟩)
    rw [← K.r _ (by linarith)]; congr 2; ring
  · refine .inr (.inl ?_)
    have := K.m ((x + 1) / 2) (by linarith) (by linarith)
    rw [show 2 * ((x + 1) / 2) - 1 = x by ring] at this
    rw [this]; exact Z.seg _ (by linarith) (by linarith)

lemma real_nV (x : ℝ) : (x : ℂ) ∉ V := fun h => by have : 0 < (x : ℂ).im := Z.sub h; simp at this

lemma real_nb (x y : ℝ) : (x : ℂ) ≠ b y := fun h => by
  have : 0 < (b y).im := Z.pos y; rw [← h] at this; simp at this

omit Z in
/-- a point off the line in the closure of a set on one side is on this side -/
lemma clo {k : ℂ ≃ₜ ℂ} {S : Set ℂ} (hS : S ⊆ k '' Hm) {q : ℂ} (hq : q ∈ closure S)
    (h : ∀ x : ℝ, k x ≠ q) : q ∈ k '' Hm :=
  by
  have h1 : q ∈ k '' closure Hm := by rw [k.image_closure]; exact closure_mono hS hq
  obtain ⟨w, hw, rfl⟩ := h1
  have h2 : closure Hm = {z | z.im ≤ 0} := closure_setOfPred_im_lt 0
  rw [h2] at hw
  refine ⟨w, show w.im < 0 from lt_of_le_of_ne hw fun h3 => h w.re ?_, rfl⟩
  congr 1; exact Complex.ext rfl (by simpa using h3.symm)

omit Z in
lemma pm_dis (k : ℂ ≃ₜ ℂ) {q : ℂ} (h : q ∈ k '' Hp) (h' : q ∈ k '' Hm) : False := by
  obtain ⟨w, hw, rfl⟩ := h
  exact lt_asymm (show 0 < w.im from hw) (k.injective.mem_set_image.1 h')

omit Z in
lemma re_dis (k : ℂ ≃ₜ ℂ) {x : ℝ} : k x ∉ k '' Hp ∧ k x ∉ k '' Hm := by
  constructor <;> intro h <;> have := k.injective.mem_set_image.1 h <;> simp [Hp, Hm] at this

omit Z in
/-- a connected set off the line that meets the lower side -/
lemma sub_m {k : ℂ ≃ₜ ℂ} {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ x : ℝ, k x ∉ S)
    (hm : (S ∩ k '' Hm).Nonempty) : S ⊆ k '' Hm :=
  by
  refine
    sub_side hS (k.isOpenMap _ Hm_open) (k.isOpenMap _ Hp_open)
      (disjoint_left.2 fun q h1 h2 => pm_dis k h2 h1) (fun q hq => ?_) hm
  obtain ⟨w, rfl⟩ := k.surjective q
  rcases real_or w with h1 | h1 | h1
  exacts [.inr ⟨w, h1, rfl⟩, .inl ⟨w, h1, rfl⟩, absurd (h1 ▸ hq) (h w.re)]

/-- existence of straightenings, with the lower half-plane on the lower side -/
lemma exists_str {δ ε : ℝ} (hδ : δ ≠ 0) (hε : ε ≠ 0) :
    ∃ k : ℂ ≃ₜ ℂ, Str b x₀ y₀ h δ ε k ∧ Hm ⊆ k '' Hm :=
  by
  have hh := Z.hpos
  let f₁ : ℝ → ℂ := fun x => ((x₀ + δ * (-1 - x) : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun x => x₀ + ((x + 1) / 2 : ℝ) * h * I
  let f₃ : ℝ → ℂ := fun x => b (y₀ + ε * (x - 1))
  have him : ∀ x, (f₂ x).im = (x + 1) / 2 * h := fun x => by simp [f₂]
  have e1 : IsClosedEmbedding f₁ :=
    by
    have :
      f₁ =
        ((↑) : ℝ → ℂ) ∘
          ((Homeomorph.subLeft (-1 : ℝ)).trans
            ((Homeomorph.mulLeft₀ δ hδ).trans (Homeomorph.addLeft x₀))) :=
      rfl
    rw [this];
    exact Complex.isometry_ofReal.isClosedEmbedding.comp (Homeomorph.isClosedEmbedding _)
  have e3 : IsClosedEmbedding f₃ :=
    Z.emb.comp
      ((Homeomorph.subRight (1 : ℝ)).trans
          ((Homeomorph.mulLeft₀ ε hε).trans (Homeomorph.addLeft y₀))).isClosedEmbedding
  have e2 : IsClosedEmbedding f₂ :=
    by
    have hr : LeftInverse (fun z : ℂ => 2 * z.im / h - 1) f₂ := fun x => by
      change 2 * (f₂ x).im / h - 1 = x; rw [him]; field_simp; ring
    exact hr.isClosedEmbedding (by fun_prop) (by fun_prop)
  let g : ℝ → ℂ := fun x => if x ≤ 1 then f₂ x else f₃ x
  have eg : IsClosedEmbedding g :=
    concat e2 e3
      (by simp only [f₂, f₃, sub_self, mul_zero, add_zero, Z.hit]; push_cast; ring)
      fun x hx y hy e => by
      rcases le_or_gt x (-1) with h1 | h1
      · have h2 : 0 < (f₃ y).im := Z.pos _
        rw [← e, him] at h2; nlinarith
      · rcases hx.eq_or_lt with rfl | h2
        · have h3 : f₂ 1 = b y₀ := by simp only [f₂, Z.hit]; push_cast; ring
          have h4 := Z.emb.injective (h3.symm.trans e)
          have h5 : ε * (y - 1) = 0 := by linarith
          rcases mul_eq_zero.1 h5 with h | h
          exacts [hε h, by linarith]
        · have h3 := Z.seg ((x + 1) / 2) (by linarith) (by linarith)
          exact Z.dis _ (show f₃ y ∈ V from e ▸ h3)
  have hgp : ∀ y, -1 < y → 0 < (g y).im := fun y hy =>
    by
    by_cases h1 : y ≤ 1
    · rw [show g y = f₂ y from ite_eq_left h1, him]; exact mul_pos (by linarith) hh
    · rw [show g y = f₃ y from ite_eq_right h1]; exact Z.pos _
  have hf0 : f₁ (-1) = g (-1) := by
    rw [show g (-1) = f₂ (-1) from ite_eq_left (by norm_num)]; simp [f₁, f₂]
  let L : ℝ → ℂ := fun x => if x ≤ -1 then f₁ x else g x
  have eL : IsClosedEmbedding L :=
    concat e1 eg hf0 fun x _ y hy e =>
      by
      have h1 := hgp y hy
      rw [← e] at h1; simp [f₁] at h1
  have L1 : ∀ u : ℝ, 0 ≤ u → L (-1 - u) = ((x₀ + δ * u : ℝ) : ℂ) := fun u hu => by
    rw [show L (-1 - u) = f₁ (-1 - u) from ite_eq_left (by linarith)]; simp only [f₁];
    congr 1; ring
  have Lg : ∀ x : ℝ, -1 ≤ x → L x = g x := fun x hx =>
    by
    rcases hx.eq_or_lt with rfl | hx
    · exact (ite_eq_left le_rfl).trans hf0
    · exact ite_eq_right (not_le.2 hx)
  have L2 : ∀ u : ℝ, 0 ≤ u → L (1 + u) = b (y₀ + ε * u) := fun u hu =>
    by
    rw [Lg _ (by linarith)]
    rcases hu.eq_or_lt with rfl | hu
    · rw [show g (1 + 0) = f₂ (1 + 0) from ite_eq_left (by norm_num)];
      simp only [f₂, mul_zero, add_zero, Z.hit]; push_cast; ring
    · rw [show g (1 + u) = f₃ (1 + u) from ite_eq_right (by linarith)]; simp only [f₃];
      congr 1; ring
  have L3 : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → L (2 * c - 1) = x₀ + c * h * I := fun c h0 h1 =>
    by
    rw [Lg _ (by linarith),
      show g (2 * c - 1) = f₂ (2 * c - 1) from ite_eq_left (by linarith)]
    simp only [f₂]; push_cast; ring
  have L0 : ∀ x, L x ∉ Hm := fun x hx =>
    by
    have hx : (L x).im < 0 := hx
    by_cases h1 : x ≤ -1
    · rw [show L x = f₁ x from ite_eq_left h1] at hx; simp [f₁] at hx
    · rw [show L x = g x from ite_eq_right h1] at hx;
      exact lt_asymm hx (hgp x (not_le.1 h1))
  obtain ⟨k₀, hk₀⟩ := line_std eL
  have hk : ∀ x : ℝ, k₀.symm x = L x := fun x => by rw [← hk₀, k₀.symm_apply_apply]
  have hS : ∀ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = L x) → Str b x₀ y₀ h δ ε k := fun k hk =>
    ⟨fun u hu => by rw [hk, L1 u hu], fun u hu => by rw [hk, L2 u hu], fun c h0 h1 => by
      rw [hk, L3 c h0 h1]⟩
  have hI : -I ∈ Hm := by change (-I).im < 0; simp
  rcases real_or (k₀ (-I)) with h1 | h1 | h1
  · have hk' : ∀ x : ℝ, (cj.trans k₀.symm) x = L x := fun x => by
      rw [Homeomorph.trans_apply, cj_real, hk]
    refine
      ⟨cj.trans k₀.symm, hS _ hk',
        sub_m Hm_conn (fun x => by rw [hk']; exact L0 x)
          ⟨-I, hI, cj (k₀ (-I)), cj_m.2 h1, ?_⟩⟩
    change k₀.symm (conj (conj (k₀ (-I)))) = -I
    rw [conj_conj, k₀.symm_apply_apply]
  · exact
      ⟨k₀.symm, hS _ hk,
        sub_m Hm_conn (fun x => by rw [hk]; exact L0 x)
          ⟨-I, hI, k₀ (-I), h1, k₀.symm_apply_apply _⟩⟩
  · refine absurd hI ?_
    rw [← k₀.symm_apply_apply (-I), h1, hk]; exact L0 _

/-- the criterion for a good side -/
lemma crit {δ ε : ℝ} (hδ : δ = 1 ∨ δ = -1) (hε : ε = 1 ∨ ε = -1) {k : ℂ ≃ₜ ℂ}
    (K : Str b x₀ y₀ h δ ε k) (hA : Hm ⊆ k '' Hm)
    (hB : ∀ u : ℝ, 0 < u → b (y₀ - ε * u) ∈ k '' Hm) : k '' Hp ⊆ V :=
  by
  refine
    Z.absorb _ (Hp_conn.image _ k.continuous.continuousOn) (fun t ht => ?_) (fun t ht => ?_)
      ?_
  · obtain ⟨u, rfl⟩ : ∃ u, t = x₀ + δ * u :=
      ⟨δ * (t - x₀), by rcases hδ with rfl | rfl <;> ring⟩
    rcases le_or_gt 0 u with hu | hu
    · rw [← K.l u hu] at ht; exact (re_dis k).1 ht
    · refine pm_dis k ht (clo hA (real_cl_m _) fun x hx => ?_)
      rcases Z.ran K x with ⟨v, hv, h1⟩ | h1 | ⟨v, -, h1⟩
      · have h2 := ofReal_injective (h1.symm.trans hx)
        have h3 : δ * (v - u) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · rcases hδ with rfl | rfl <;> norm_num at h4
        · linarith
      · rw [hx] at h1; exact Z.real_nV _ h1
      · exact Z.real_nb _ _ (hx.symm.trans h1)
  · obtain ⟨u, rfl⟩ : ∃ u, t = y₀ + ε * u :=
      ⟨ε * (t - y₀), by rcases hε with rfl | rfl <;> ring⟩
    rcases le_or_gt 0 u with hu | hu
    · rw [← K.r u hu] at ht; exact (re_dis k).1 ht
    · refine pm_dis k ht ?_
      have := hB (-u) (by linarith)
      rwa [show y₀ - ε * -u = y₀ + ε * u by ring] at this
  · have h1 : k ((0 : ℝ) : ℂ) ∈ closure (k '' Hp) := by rw [← k.image_closure]; exact ⟨_,
      real_cl_p 0, rfl⟩
    have h2 : k ((0 : ℝ) : ℂ) ∈ V :=
      by
      have := K.m (1 / 2) (by norm_num) (by norm_num)
      rw [show (2 * (1 / 2) - 1 : ℝ) = 0 by norm_num] at this
      rw [this]; exact Z.seg _ (by norm_num) (by norm_num)
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h1 V Z.op h2
    exact ⟨q, hq', hq⟩

/-- a point of `b` or of `ℝ` in the other direction is not on the line -/
lemma off_b {δ ε : ℝ} (hε : ε = 1 ∨ ε = -1) {k : ℂ ≃ₜ ℂ} (K : Str b x₀ y₀ h δ ε k) {u : ℝ}
    (hu : 0 < u) (x : ℝ) : k x ≠ b (y₀ - ε * u) := fun hx =>
  by
  rcases Z.ran K x with ⟨v, hv, h1⟩ | h1 | ⟨v, hv, h1⟩
  · exact Z.real_nb _ _ (h1.symm.trans hx)
  · rw [hx] at h1; exact Z.dis _ h1
  · have h2 := Z.emb.injective (h1.symm.trans hx)
    have h3 : ε * (v + u) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rcases hε with rfl | rfl <;> norm_num at h4
    · linarith

/-- the second part of `V` -/
lemma step {δ ε : ℝ} (hδ : δ = 1 ∨ δ = -1) (hε : ε = 1 ∨ ε = -1) {k₁ : ℂ ≃ₜ ℂ}
    (K₁ : Str b x₀ y₀ h δ ε k₁) (h₁ : k₁ '' Hp ⊆ V) :
    ∃ k₂ : ℂ ≃ₜ ℂ, Str b x₀ y₀ h (-δ) (-ε) k₂ ∧ k₂ '' Hp ⊆ V :=
  by
  have hδ' : -δ = 1 ∨ -δ = -1 := by rcases hδ with rfl | rfl <;> simp
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hne : ∀ {a : ℝ}, a = 1 ∨ a = -1 → a ≠ 0 := by rintro a (rfl | rfl) <;> norm_num
  obtain ⟨k₂, K₂, hA⟩ := Z.exists_str (hne hδ') (hne hε')
  refine
    ⟨k₂, K₂, Z.crit hδ' hε' K₂ hA ?_⟩
      -- the good side of the first line lies on the lower side of the second
  have h1 : k₁ '' Hp ⊆ k₂ '' Hm :=
    by
    refine sub_m (Hp_conn.image _ k₁.continuous.continuousOn) (fun x hx => ?_) ?_
    · rcases Z.ran K₂ x with ⟨v, hv, h2⟩ | h2 | ⟨v, hv, h2⟩
      · exact Z.real_nV _ (h2 ▸ h₁ hx)
      · -- a point of the crosscut
        rcases le_or_gt x (-1) with h3 | h3
        · have := K₂.l (-1 - x) (by linarith)
          rw [show -1 - (-1 - x) = x by ring] at this
          rw [this] at h2; exact Z.real_nV _ h2
        rcases le_or_gt 1 x with h4 | h4
        · have := K₂.r (x - 1) (by linarith)
          rw [show 1 + (x - 1) = x by ring] at this
          rw [this] at h2; exact Z.dis _ h2
        have e1 := K₂.m ((x + 1) / 2) (by linarith) (by linarith)
        have e2 := K₁.m ((x + 1) / 2) (by linarith) (by linarith)
        rw [show 2 * ((x + 1) / 2) - 1 = x by ring] at e1 e2
        rw [e1, ← e2] at hx
        exact (re_dis k₁).1 hx
      · exact Z.dis _ (h2 ▸ h₁ hx)
    · have h2 : ((x₀ + δ * 1 : ℝ) : ℂ) ∈ k₂ '' Hm :=
        by
        refine clo hA (real_cl_m _) fun x hx => ?_
        rcases Z.ran K₂ x with ⟨v, hv, h1⟩ | h1 | ⟨v, -, h1⟩
        · have h2 := ofReal_injective (h1.symm.trans hx)
          have h3 : δ * (v + 1) = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact hne hδ h4
          · linarith
        · rw [hx] at h1; exact Z.real_nV _ h1
        · exact Z.real_nb _ _ (hx.symm.trans h1)
      have h3 : ((x₀ + δ * 1 : ℝ) : ℂ) ∈ closure (k₁ '' Hp) := by
        rw [← K₁.l 1 zero_le_one, ← k₁.image_closure]; exact ⟨_, real_cl_p _, rfl⟩
      obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h3 _ (k₂.isOpenMap _ Hm_open) h2
      exact ⟨q, hq', hq⟩
  intro u hu
  refine clo h1 ?_ (Z.off_b hε' K₂ hu)
  rw [show y₀ - -ε * u = y₀ + ε * u by ring, ← K₁.r u hu.le, ← k₁.image_closure]
  exact ⟨_, real_cl_p _, rfl⟩

/-- **The region is the union of two half-planes.** -/
theorem halves : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∃ k₁ : ℂ ≃ₜ ℂ, Str b x₀ y₀ h 1 ε k₁ ∧ k₁ '' Hp ⊆ V)
    ∧ ∃ k₂ : ℂ ≃ₜ ℂ, Str b x₀ y₀ h (-1) (-ε) k₂ ∧ k₂ '' Hp ⊆ V := by
  obtain ⟨k₁, K₁, hA⟩ := Z.exists_str (δ := 1) (ε := 1) one_ne_zero one_ne_zero
  by_cases hB : ∀ u : ℝ, 0 < u → b (y₀ - 1 * u) ∈ k₁ '' Hm
  · have h1 := Z.crit (.inl rfl) (.inl rfl) K₁ hA hB
    exact ⟨1, .inl rfl, ⟨k₁, K₁, h1⟩, Z.step (.inl rfl) (.inl rfl) K₁ h1⟩
  push Not at hB
  obtain ⟨u₁, hu₁, h1⟩ := hB
  -- the other half of `b` is on the upper side
  have h2 : ∀ u : ℝ, 0 < u → b (y₀ - 1 * u) ∉ k₁ '' Hm := fun u hu hc => by
    have h3 : IsPreconnected ((fun u : ℝ => b (y₀ - 1 * u)) '' Ioi 0) := isPreconnected_Ioi.image
        _ (Z.emb.continuous.comp (by fun_prop)).continuousOn
    have h4 := sub_m (k := k₁) h3
      (fun x => by rintro ⟨v, hv, e⟩; exact Z.off_b (.inl rfl) K₁ hv x e.symm)
      ⟨_, ⟨u, hu, rfl⟩, hc⟩
    exact h1 (h4 ⟨u₁, hu₁, rfl⟩)
  obtain ⟨k, K, hA'⟩ := Z.exists_str (δ := 1) (ε := -1) one_ne_zero (by norm_num)
  have h3 : k₁ '' Hm ⊆ k '' Hm := by
    refine sub_m (Hm_conn.image _ k₁.continuous.continuousOn) (fun x hx => ?_) ⟨-I,
        hA (by change (-I).im < 0; simp), hA' (by change (-I).im < 0; simp)⟩
    rcases le_or_gt x (-1) with h3 | h3
    · have e1 := K.l (-1 - x) (by linarith)
      have e2 := K₁.l (-1 - x) (by linarith)
      rw [show -1 - (-1 - x) = x by ring] at e1 e2
      rw [e1, ← e2] at hx; exact (re_dis k₁).2 hx
    rcases le_or_gt x 1 with h4 | h4
    · have e1 := K.m ((x + 1) / 2) (by linarith) (by linarith)
      have e2 := K₁.m ((x + 1) / 2) (by linarith) (by linarith)
      rw [show 2 * ((x + 1) / 2) - 1 = x by ring] at e1 e2
      rw [e1, ← e2] at hx; exact (re_dis k₁).2 hx
    · have e1 := K.r (x - 1) (by linarith)
      rw [show 1 + (x - 1) = x by ring, show y₀ + -1 * (x - 1) = y₀ - 1 * (x - 1) by ring] at e1
      rw [e1] at hx; exact h2 _ (by linarith) hx
  have h4 := Z.crit (.inl rfl) (.inr rfl) K hA' fun u hu => by
    refine clo h3 ?_ (Z.off_b (.inr rfl) K hu)
    rw [show y₀ - -1 * u = y₀ + 1 * u by ring, ← K₁.r u hu.le, ← k₁.image_closure]
    exact ⟨_, real_cl_m _, rfl⟩
  exact ⟨-1, .inr rfl, ⟨k, K, h4⟩, Z.step (.inl rfl) (.inr rfl) K h4⟩

end Cut

end MLC.Sf
