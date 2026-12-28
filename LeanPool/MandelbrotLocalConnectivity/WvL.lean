/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLD
public import LeanPool.MandelbrotLocalConnectivity.GrA

/-!
# The angle of a point

`Rs c E`: `E` is a closed set that consists of whole rays (countably many) and finitely many
points of the filled Julia set. Examples: a ray that lands, with its end; unions; preimages,
images under `f^m`; `-E`.

* `Rs.dense`: the complement is dense;
* **`Rs.has`: each component of the complement contains a whole ray.** So a point off `E` has an
  angle: `Has c E z θ`.
* `Has.sec`: the angle tells whether the point is in a sector that is bounded by rays in `E`;
  `Has.iter`, `Has.neg`: the angle of `f^m z` and of `-z`.

All questions on the position of a point with respect to sectors become questions on angles.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- a closed set of rays and finitely many points of the filled Julia set -/
structure Rs (c : ℂ) (E : Set ℂ) : Prop where
  closed : IsClosed E
  fin : (E ∩ fill c).Finite
  sat : ∀ θ u v, 0 < u → 0 < v → Rb c θ u ∈ E → Rb c θ v ∈ E
  ang : {θ | Rb c θ 1 ∈ E}.Countable

/-- the component of `z` in the complement of `E` contains the ray `θ` -/
def Has (c : ℂ) (E : Set ℂ) (z : ℂ) (θ : ℝ) : Prop :=
  z ∉ E ∧ ∀ v, 0 < v → Rb c θ v ∈ connectedComponentIn Eᶜ z

variable {c x z : ℂ} {E E' : Set ℂ} {θ s s' : ℝ}

lemma dynM (hc : c ∈ M) : Dyn (Rb c) (fill c) (f c) (Gr c) := MilS.itf.dyn hc

lemma ray_pt (hc : c ∈ M) (hz : z ∉ fill c) : ∃ θ u : ℝ, 0 < u ∧ z = Rb c θ u := by
  obtain ⟨θ, h⟩ := ray_surj MilS.itf.boe MilS.itf.eq hc hz
  exact ⟨θ, _, Gr_pos hz, h⟩

namespace Rs

lemma ray (hc : c ∈ M) (hx : x ∈ fill c) (l : Ld (Rb c) s x) : Rs c (ry (Rb c) x s) :=
  by
  have X := dynM hc
  refine
    ⟨X.ry_closed l, (finite_singleton x).subset fun z hz => X.mem_K_ry hz.2 hz.1,
      fun θ u v hu hv h => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := X.ray_mem_ry hx hu h
    rw [X.ry_add]; exact Or.inr ⟨v, hv, rfl⟩
  · refine (countable_range fun k : ℤ => s - k).mono fun θ h => ?_
    obtain ⟨k, hk⟩ := X.ray_mem_ry hx one_pos h
    exact ⟨k, by simp only [hk]; ring⟩

lemma union (h : Rs c E) (h' : Rs c E') : Rs c (E ∪ E') :=
  ⟨h.closed.union h'.closed, by rw [union_inter_distrib_right]; exact h.fin.union h'.fin,
    fun θ u v hu hv => Or.imp (h.sat θ u v hu hv) (h'.sat θ u v hu hv), h.ang.union h'.ang⟩

lemma pre (hc : c ∈ M) (h : Rs c E) (m : ℕ) : Rs c ((f c)^[m] ⁻¹' E) :=
  by
  have X := dynM hc
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  refine
    ⟨h.closed.preimage (Pseudo.f_iter_diff c m).continuous,
      (RayL.finite_pre c m h.fin).subset fun z hz => ⟨hz.1, X.mem_iter hz.2 m⟩,
      fun θ u v hu hv h1 => ?_, ?_⟩
  · rw [mem_preimage, X.step_iter _ _ _ hu] at h1
    rw [mem_preimage, X.step_iter _ _ _ hv]
    exact h.sat _ _ _ (by positivity) (by positivity) h1
  · refine
      (h.ang.preimage (f := fun θ : ℝ => 2 ^ m * θ) (mul_right_injective₀ hp.ne')).mono
        fun θ h1 => ?_
    rw [mem_ofPred_eq, mem_preimage, X.step_iter _ _ _ one_pos] at h1
    exact h.sat _ _ _ (by positivity) one_pos h1

lemma neg (hc : c ∈ M) (h : Rs c E) : Rs c (Neg.neg ⁻¹' E) :=
  by
  have X := dynM hc
  refine
    ⟨h.closed.preimage continuous_neg,
      ((h.fin.preimage (neg_injective.injOn)).subset fun z hz => ⟨hz.1, X.nK _ hz.2⟩),
      fun θ u v hu hv h1 => ?_, ?_⟩
  · rw [mem_preimage, ← X.neg _ _ hu] at h1
    rw [mem_preimage, ← X.neg _ _ hv]; exact h.sat _ _ _ hu hv h1
  · refine
      (h.ang.preimage (f := fun θ : ℝ => θ + 1 / 2) (add_left_injective _)).mono fun θ h1 =>
        ?_
    rw [mem_ofPred_eq, mem_preimage, ← X.neg _ _ one_pos] at h1; exact h1

lemma img (hc : c ∈ M) (h : Rs c E) (m : ℕ) : Rs c ((f c)^[m] '' E) :=
  by
  have X := dynM hc
  have hp : (0 : ℝ) < 2 ^ m := by
    positivity
      -- a point of a ray in the image
  have key :
    ∀ θ u,
      0 < u →
        Rb c θ u ∈ (f c)^[m] '' E →
          ∃ θ' : ℝ, (∀ v, 0 < v → Rb c θ' v ∈ E) ∧ ∃ k : ℤ, θ = 2 ^ m * θ' + k :=
    fun θ u hu ⟨z, hz, e⟩ =>
    by
    have h1 : z ∉ fill c := fun h' => X.esc θ u hu (e ▸ X.mem_iter h' m)
    obtain ⟨θ', u', hu', rfl⟩ := ray_pt hc h1
    rw [X.step_iter _ _ _ hu'] at e
    obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ (by positivity) hu).1 e
    exact ⟨θ', fun v hv => h.sat _ _ _ hu' hv hz, k, hk⟩
  refine
    ⟨(Pb.proper_iter c m).isClosedMap _ h.closed, (h.fin.image (f c)^[m]).subset ?_,
      fun θ u v hu hv h1 => ?_, ?_⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, h1⟩
    exact ⟨z, ⟨hz, Gr.fill_iter m h1⟩, rfl⟩
  · obtain ⟨θ', h2, k, rfl⟩ := key θ u hu h1
    refine ⟨_, h2 (v / 2 ^ m) (by positivity), ?_⟩
    rw [X.step_iter _ _ _ (by positivity), X.add _ _ hv]; congr 1; field_simp
  · refine
      ((h.ang.prod (countable_univ (α := ℤ))).image fun q : ℝ × ℤ => 2 ^ m * q.1 + q.2).mono
        fun θ h1 => ?_
    obtain ⟨θ', h2, k, rfl⟩ := key θ 1 one_pos h1
    exact ⟨(θ', k), ⟨h2 1 one_pos, mem_univ _⟩, rfl⟩

/-- **The complement is dense.** -/
theorem dense (hc : c ∈ M) (h : Rs c E) : Dense Eᶜ := by
  have X := dynM hc
  have key : ∀ θ u : ℝ, 0 < u → Rb c θ u ∈ closure Eᶜ := fun θ u hu => by
    have h1 : ContinuousAt (fun θ' : ℝ => Rb c θ' u) θ := (X.cont.continuousAt ((isOpen_univ.prod
        isOpen_Ioi).mem_nhds (x := (θ, u)) ⟨mem_univ _, hu⟩)).comp (f := fun θ' : ℝ => (θ', u))
        (by fun_prop)
    refine h1.continuousWithinAt.mem_closure (s := {θ | Rb c θ 1 ∈ E}ᶜ) (h.ang.dense_compl ℝ θ)
        fun θ' h' h'' => h' (h.sat _ _ _ hu one_pos h'')
  refine fun z => ?_
  by_contra hz
  -- a neighborhood of `z` in `E` contains a point of a ray
  have ho : (closure Eᶜ)ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hz
  have hinf : ((closure Eᶜ)ᶜ).Infinite := infinite_of_mem_nhds z ho
  obtain ⟨w, hw, hw'⟩ := (hinf.sdiff h.fin).nonempty
  have hwE : w ∈ E := by by_contra h'; exact hw (subset_closure h')
  obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc fun h' => hw' ⟨hwE, h'⟩
  exact hw (key θ u hu)

/-- **Each component of the complement contains a ray.** -/
theorem has (hc : c ∈ M) (h : Rs c E) (hz : z ∉ E) : ∃ θ, Has c E z θ :=
  by
  have X := dynM hc
  set W := connectedComponentIn Eᶜ z with hW
  have hWo : IsOpen W := h.closed.isOpen_compl.connectedComponentIn
  have hzW : z ∈ W := mem_connectedComponentIn hz
  by_cases hf : W ⊆ fill c
  · exfalso
    have h1 : closure W ⊆ fill c := (Tn.fill_compact hc).isClosed.closure_subset_iff.2 hf
    have h2 : ∀ w ∈ closure W, w ∉ E ∩ fill c → w ∈ W := fun w hw hn =>
      McL.comp_rel_closed hw fun h' => hn ⟨h', h1 hw⟩
    have h3 : IsPreconnected (E ∩ fill c)ᶜ :=
      (h.fin.countable.isConnected_compl_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
    have h4 : W ⊆ (E ∩ fill c)ᶜ := fun w hw e => connectedComponentIn_subset _ _ hw e.1
    have h5 : (E ∩ fill c)ᶜ ⊆ W :=
      h3.subset_left_of_subset_union hWo isClosed_closure.isOpen_compl
        (disjoint_left.2 fun w h h' => h' (subset_closure h))
        (fun w hw => (em (w ∈ closure W)).imp (fun h' => h2 w h' hw) id) ⟨z, h4 hzW, hzW⟩
    exact X.esc 0 1 one_pos (hf (h5 fun e => X.esc 0 1 one_pos e.2))
  · obtain ⟨v, hv, hv'⟩ := not_subset.1 hf
    obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc hv'
    refine ⟨θ, hz, fun t ht => ?_⟩
    rw [← hW, hW, connectedComponentIn_eq hv]
    refine
      (isPreconnected_Ioi.image _ (X.cray θ)).subset_connectedComponentIn ⟨_, hu, rfl⟩ ?_
        ⟨t, ht, rfl⟩
    rintro _ ⟨a, ha, rfl⟩ h'
    exact connectedComponentIn_subset _ _ hv (h.sat _ _ _ ha hu h')

end Rs

namespace Has

lemma mono (h : Has c E' z θ) (hE : E ⊆ E') : Has c E z θ :=
  ⟨fun h' => h.1 (hE h'), fun v hv =>
    connectedComponentIn_mono _ (compl_subset_compl.2 hE) (h.2 v hv)⟩

/-- it suffices to have some connected set -/
lemma of_conn {C : Set ℂ} (hC : IsPreconnected C) (hz : z ∈ C) (hd : Disjoint C E)
    (h : ∀ v, 0 < v → Rb c θ v ∈ C) : Has c E z θ :=
  ⟨disjoint_left.1 hd hz, fun v hv =>
    hC.subset_connectedComponentIn hz (fun _ hw => disjoint_left.1 hd hw) (h v hv)⟩

lemma add (hc : c ∈ M) (h : Has c E z θ) (k : ℤ) : Has c E z (θ + k) :=
  ⟨h.1, fun v hv => by rw [(dynM hc).add _ _ hv]; exact h.2 v hv⟩

/-- the angle is not that of a ray in `E` -/
lemma ne (h : Has c E z θ) (hE : ry (Rb c) x s ⊆ E) : θ ≠ s := fun e =>
  connectedComponentIn_subset _ _ (h.2 1 one_pos)
    (hE (Or.inr ⟨1, mem_Ioi.2 one_pos, by rw [e]⟩))

/-- **The angle tells whether the point is in the sector.** -/
theorem sec (hc : c ∈ M) (h : Has c E z θ) (hx : x ∈ fill c) (h0 : s < s') (h1 : s' < s + 1)
    (l : Ld (Rb c) s x) (l' : Ld (Rb c) s' x) (hE : ry (Rb c) x s ∪ ry (Rb c) x s' ⊆ E) :
    z ∈ Sec (Rb c) x s s' ↔ ∃ k : ℤ, θ + k ∈ Ioo s s' :=
  by
  have X := dynM hc
  have hsub : connectedComponentIn Eᶜ z ⊆ (ry (Rb c) x s ∪ ry (Rb c) x s')ᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hE)
  have hzW := mem_connectedComponentIn (F := Eᶜ) h.1
  have hm : (s + s') / 2 ∈ Ioo s s' := ⟨by linarith, by linarith⟩
  have hb := X.avoid hx h1 hm one_pos
  constructor
  · intro hz
    exact
      X.angle_sec Tn.hyps.jan hx h0 h1 l l' one_pos
        (comp_sub hb isPreconnected_connectedComponentIn hsub hzW hz (h.2 1 one_pos))
  · rintro ⟨k, hk⟩
    have h2 := X.mem_sec hx h0 h1 hk one_pos
    rw [X.add _ _ one_pos] at h2
    exact comp_sub hb isPreconnected_connectedComponentIn hsub (h.2 1 one_pos) h2 hzW

/-- the angle of the image under a continuous map -/
lemma map {g : ℂ → ℂ} {θ' : ℝ} (hg : Continuous g) (h : Has c (g ⁻¹' E) z θ)
    (hr : ∀ v, 0 < v → ∃ u, 0 < u ∧ g (Rb c θ u) = Rb c θ' v) : Has c E (g z) θ' :=
  by
  refine
    of_conn (isPreconnected_connectedComponentIn.image g hg.continuousOn)
      (mem_image_of_mem g (mem_connectedComponentIn (F := (g ⁻¹' E)ᶜ) h.1))
      (disjoint_left.2 ?_) fun v hv => ?_
  · rintro _ ⟨w, hw, rfl⟩ h'; exact connectedComponentIn_subset _ _ hw h'
  · obtain ⟨u, hu, e⟩ := hr v hv; exact ⟨_, h.2 u hu, e⟩

lemma iter (hc : c ∈ M) {m : ℕ} (h : Has c ((f c)^[m] ⁻¹' E) z θ) :
    Has c E ((f c)^[m] z) (2 ^ m * θ) :=
  h.map (Pseudo.f_iter_diff c m).continuous fun v hv =>
    ⟨v / 2 ^ m, by positivity, by
      rw [(dynM hc).step_iter _ _ _ (by positivity)]; congr 1; field_simp⟩

lemma neg (hc : c ∈ M) (h : Has c (Neg.neg ⁻¹' E) z θ) : Has c E (-z) (θ + 1 / 2) :=
  h.map continuous_neg fun v hv => ⟨v, hv, ((dynM hc).neg _ _ hv).symm⟩

end Has

/-- the position of a ray, with its end, with respect to a sector at another point -/
lemma ry_sec (hc : c ∈ M) {q : ℂ} (hx : x ∈ fill c) (hq : q ∈ fill c) (hqx : q ≠ x)
    (h0 : s < s') (h1 : s' < s + 1) (l : Ld (Rb c) s x) (l' : Ld (Rb c) s' x)
    (lq : Ld (Rb c) θ q) (hz : z ∈ ry (Rb c) q θ) :
    z ∈ Sec (Rb c) x s s' ↔ ∃ k : ℤ, θ + k ∈ Ioo s s' :=
  by
  have X := dynM hc
  exact
    (Has.of_conn (X.ry_conn lq) hz
          ((X.ry_disj hq hx lq l hqx).union_right (X.ry_disj hq hx lq l' hqx)) fun v hv =>
          Or.inr ⟨v, hv, rfl⟩).sec
      hc hx h0 h1 l l' Subset.rfl

/-- a point of an open set, whose image is in the closure of an open set -/
lemma clos_of {g : ℂ → ℂ} (hg : IsOpenMap g) (hgc : Continuous g) {O A D : Set ℂ}
    (hO : IsOpen O) (hA : IsOpen A) (hD : Dense D) (hz : z ∈ O) (hz' : g z ∈ closure A) :
    z ∈ closure ((O ∩ g ⁻¹' A) ∩ D) := by
  exact
    closure_minimal (hD.open_subset_closure_inter (hO.inter (hA.preimage hgc)))
      isClosed_closure
      (hO.inter_closure ⟨hz, hg.preimage_closure_subset_closure_preimage hz'⟩)

end MLC.Wv
