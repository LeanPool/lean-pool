/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvD
public import LeanPool.MandelbrotLocalConnectivity.FlC

/-!
# Waves, V: sides

Package W4, D1 (`notes-review/W4-blueprint.md`). `Rgn c S z z' u u'` is the component between two
rays that end in `S`; `Side c S T u u'`: nothing of `T` is between them.

* `Rg2.ray_in`, `Rg2.ray`, `Rg2.rys`, `Rg2.pre`: the region contains the rays of the arc and no
  other ray; the same for its images under `f^m`; `petal_ray_in`, `petal_ray` for the petals;
* **`lift`: a region at a set in the petal `f^i (…)` of a strip is the image of a connected set
  `W` in the strip 0**, and `f^m W` avoids the rays that `f^m` does not hit by an angle of the
  arc. (For `i > 0` it does not suffice to argue
  in the strip `i`: `f^i` is injective on the strip only, so a point of the strip `i` off the
  petal can be mapped into the petal by `f^n`.)
* **`waveSide`**: the two sides of a petal are sides for the tree, and each contains two sides for
  the preimage of the tree under `f^{2n}`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- the two sides `d = false, true` of the petal `i` of a level -/
def sd (n : ℕ) (t t' : ℝ) (i : ℕ) (d : Bool) : ℝ × ℝ :=
  if d then (2 ^ i * hh t' n t, 2 ^ i * t') else (2 ^ i * t, 2 ^ i * hh t n t')
/-- `f^m` maps the interval `I` of angles onto `J` -/
def Onto (m : ℕ) (I J : ℝ × ℝ) : Prop := ∃ a : ℤ, 2 ^ m * I.1 = J.1 + a ∧ 2 ^ m * I.2 = J.2 + a
/-- the component between the rays `u < u'` that land at `z`, `z'` in `S` -/
def Rgn (c : ℂ) (S : Set ℂ) (z z' : ℂ) (u u' : ℝ) : Set ℂ :=
  connectedComponentIn (S ∪ (ry (Rb c) z u ∪ ry (Rb c) z' u'))ᶜ (Rb c ((u + u') / 2) 1)
/-- nothing of `T` is attached to `S` between the rays `u < u'` -/
def Side (c : ℂ) (S T : Set ℂ) (u u' : ℝ) : Prop :=
  u < u' ∧
    u' < u + 1 ∧
      ∃ z ∈ S, ∃ z' ∈ S, Ld (Rb c) u z ∧ Ld (Rb c) u' z' ∧ Disjoint T (Rgn c S z z' u u')

/-! ## 1. The region between two rays -/

lemma int_no {k : ℤ} (h : (-1 : ℝ) < k) (h' : (k : ℝ) < 0) : False := by
  have h1 : (-1 : ℤ) < k := by exact_mod_cast h
  have h2 : k < (0 : ℤ) := by exact_mod_cast h'
  omega

/-- a preimage of a point with a ray has a ray with a preimage of the angle -/
lemma ld_lift {c : ℂ} (hc : c ∈ M) (m : ℕ) :
    ∀ {α : ℝ} {p w : ℂ},
      Ld (Rb c) α p →
        (f c)^[m] w = p → ∃ θ : ℝ, ∃ k : ℤ, Ld (Rb c) θ w ∧ 2 ^ m * θ = α + k :=
  by
  induction m with
  | zero => intro α p w h e; exact ⟨α, 0, by rwa [show w = p from e], by simp⟩
  | succ m ih =>
    intro α p w h e
    rw [Function.iterate_succ_apply'] at e
    obtain ⟨p', e', h'⟩ := pow_ld (dynM hc) 1 h
    rw [Function.iterate_one] at e'
    rw [pow_one] at h'
    have h1 : ∃ β : ℝ, ∃ k : ℤ, Ld (Rb c) β ((f c)^[m] w) ∧ 2 * β = α + k :=
      by
      rcases f_sq.1 (e.trans e'.symm) with h2 | h2
      · exact ⟨α / 2, 0, by rwa [h2], by push_cast; ring⟩
      · exact ⟨α / 2 + 1 / 2, 1, by rw [h2]; exact (dynM hc).ld_neg h', by push_cast; ring⟩
    obtain ⟨β, k, h2, h3⟩ := h1
    obtain ⟨θ, k', h4, h5⟩ := ih h2 rfl
    exact ⟨θ, k + 2 * k', h4, by rw [pow_succ']; push_cast; linear_combination 2 * h5 + h3⟩

section
variable {c z z' : ℂ} {S : Set ℂ} {u u' : ℝ}

/-- a full continuum in the filled Julia set with two rays -/
structure Rg2 (c : ℂ) (S : Set ℂ) (z z' : ℂ) (u u' : ℝ) : Prop where
  hc : c ∈ M
  cpt : IsCompact S
  conn : IsPreconnected S
  full : IsPreconnected Sᶜ
  sub : S ⊆ fill c
  hz : z ∈ S
  hz' : z' ∈ S
  l : Ld (Rb c) u z
  l' : Ld (Rb c) u' z'
  lt : u < u'
  lt1 : u' < u + 1

namespace Rg2
variable (R : Rg2 c S z z' u u')
include R

lemma isOpen : IsOpen (Rgn c S z z' u u') :=
  (R.cpt.isClosed.union
      (((dynM R.hc).ry_closed R.l).union
        ((dynM R.hc).ry_closed R.l'))).isOpen_compl.connectedComponentIn

/-- the rays of the arc are not in the boundary -/
lemma off {θ v : ℝ} (hθ : θ ∈ Ioo u u') (hv : 0 < v) :
    Rb c θ v ∈ (S ∪ (ry (Rb c) z u ∪ ry (Rb c) z' u'))ᶜ := fun h =>
  by
  have X := dynM R.hc
  rcases h with h | h | h
  · exact X.esc _ _ hv (R.sub h)
  · obtain ⟨k, hk⟩ := X.ray_mem_ry (R.sub R.hz) hv h
    exact int_no (k := k) (by linarith [hθ.1, hθ.2, R.lt1]) (by linarith [hθ.1])
  · obtain ⟨k, hk⟩ := X.ray_mem_ry (R.sub R.hz') hv h
    exact
      int_no (k := -k) (by push_cast; linarith [hθ.1, hθ.2, R.lt1])
        (by push_cast; linarith [hθ.2])

lemma mid : Rb c ((u + u') / 2) 1 ∈ Rgn c S z z' u u' :=
  mem_connectedComponentIn (R.off ⟨by linarith [R.lt], by linarith [R.lt]⟩ one_pos)

/-- the rays of the arc are in the region -/
lemma ray_in {θ v : ℝ} (hθ : θ ∈ Ioo u u') (hv : 0 < v) : Rb c θ v ∈ Rgn c S z z' u u' :=
  by
  refine
    ((dynM R.hc).box_conn u u').subset_connectedComponentIn
      ⟨((u + u') / 2, 1), ⟨⟨by linarith [R.lt], by linarith [R.lt]⟩, mem_Ioi.2 one_pos⟩,
        rfl⟩
      ?_ ⟨(θ, v), ⟨hθ, hv⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩; exact R.off hq.1 hq.2

/-- **the region contains no other ray** -/
theorem ray {θ v : ℝ} (hθ : ∀ k : ℤ, θ + k ∉ Ioo u u') (hv : 0 < v) :
    Rb c θ v ∉ Rgn c S z z' u u' := fun h =>
  by
  have X := dynM R.hc
  set k := -⌊θ - u⌋ with hk
  have h1 : u ≤ θ + k := by have := Int.floor_le (θ - u); rw [hk]; push_cast; linarith
  have h2 : θ + k < u + 1 := by have := Int.lt_floor_add_one (θ - u); rw [hk]; push_cast; linarith
  rw [← X.add θ k hv] at h
  have h0 := connectedComponentIn_subset _ _ h
  rcases h1.eq_or_lt with h3 | h3
  · exact h0 (Or.inr (Or.inl (Or.inr ⟨v, hv, by rw [h3]⟩)))
  have h4 : u' ≤ θ + k := le_of_not_gt fun h4 => hθ k ⟨h3, h4⟩
  rcases h4.eq_or_lt with h4 | h4
  · exact h0 (Or.inr (Or.inr (Or.inr ⟨v, hv, by rw [h4]⟩)))
  exact
    StarRot.Ex.sep2 X.toEx Tn.hyps.jan R.cpt R.conn R.full
      (fun θ t ht h => X.esc θ t ht (R.sub h)) R.hz R.hz' R.l R.l' R.lt R.lt1 (α :=
      (u + u') / 2) ⟨by linarith [R.lt], by linarith [R.lt]⟩ ⟨h4, h2⟩ one_pos hv
      isPreconnected_connectedComponentIn R.mid h (connectedComponentIn_subset _ _)

/-- the same with the end point -/
theorem rys {θ : ℝ} {q : ℂ} (l : Ld (Rb c) θ q) (hθ : ∀ k : ℤ, θ + k ∉ Ioo u u') :
    Disjoint (Rgn c S z z' u u') (ry (Rb c) q θ) :=
  disjoint_left.2 fun w hw hw' =>
    by
    rcases hw' with rfl | ⟨v, hv, rfl⟩
    · obtain ⟨v, h1, h2⟩ :=
        ((l.eventually (R.isOpen.mem_nhds hw)).and self_mem_nhdsWithin).exists
      exact R.ray hθ h2 h1
    · exact R.ray hθ hv hw

/-- **the image of the region under `f^m` avoids the rays that are not hit by the arc** -/
theorem pre {α : ℝ} {p : ℂ} (m : ℕ) (l : Ld (Rb c) α p)
    (h : ∀ θ ∈ Ioo u u', ∀ k : ℤ, 2 ^ m * θ ≠ α + k) {w : ℂ} (hw : w ∈ Rgn c S z z' u u') :
    (f c)^[m] w ∉ ry (Rb c) p α := fun h1 =>
  by
  have X := dynM R.hc
  have key : ∀ (θ : ℝ) (k : ℤ), 2 ^ m * θ = α + k → ∀ k' : ℤ, θ + k' ∉ Ioo u u' :=
    fun θ k e k' hk' => h _ hk' (k + 2 ^ m * k') (by push_cast; linear_combination e)
  rcases h1 with h1 | ⟨v, hv, h1⟩
  · obtain ⟨θ, k, h2, h3⟩ := ld_lift R.hc m l h1
    exact disjoint_left.1 (R.rys h2 (key θ k h3)) hw (Or.inl rfl)
  · have hwf : w ∉ fill c := fun h' => X.esc α v hv (h1 ▸ X.mem_iter h' m)
    obtain ⟨θ, s, hs, rfl⟩ := ray_pt R.hc hwf
    rw [X.step_iter _ _ _ hs] at h1
    obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ hv (by positivity)).1 h1
    exact R.ray (key θ k hk) hs hw
end Rg2
end

/-! ## 2. The lift of a region to the strip 0 -/

section
variable {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

/-- a petal with two rays -/
lemma petal_rg2 (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n) {z z' : ℂ} {u u' : ℝ}
    (hz : z ∈ (f c)^[i] '' K) (hz' : z' ∈ (f c)^[i] '' K) (l : Ld (Rb c) u z)
    (l' : Ld (Rb c) u' z') (h : u < u') (h' : u' < u + 1) :
    Rg2 c ((f c)^[i] '' K) z z' u u' :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  have hco := (Pseudo.f_iter_diff c i).continuous
  have hKfull : IsPreconnected Kᶜ := full_of_esc L.hc L.I.sub fun z hz => K_esc L 0 hz
  exact
    ⟨L.hc, (K_cpt L).image hco, L.I.conn.image _ hco.continuousOn,
      Tn.borsuk _ _ (K_cpt L) hKfull hco.continuousOn ((X.inj_i hi).mono X.cl), by
      rintro _ ⟨w, hw, rfl⟩; exact L.dyn.mem_iter (L.I.sub hw) i, hz, hz', l, l', h, h'⟩

/-- the rays of the strip -/
lemma ray_strip0 (L : Lv c n t t' y y' K) {θ v : ℝ}
    (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t) / 2 ^ n) t') (hv : 0 < v) :
    Rb c θ v ∈ Sec' (Rb c) n y y' t t' :=
  hθ.elim (fun h => L.A.mem_sec' h hv) fun h => Pb.up L.A h hv

/-- the four boundary rays are in the closed strip -/
lemma four_clos (L : Lv c n t t' y y' K) {θ v : ℝ}
    (hθ : θ ∈ Icc t (t + (t' - t) / 2 ^ n) ∪ Icc (t' - (t' - t) / 2 ^ n) t') (hv : 0 < v) :
    Rb c θ v ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have h1 : ContinuousAt (fun θ' : ℝ => Rb c θ' v) θ :=
    (L.dyn.cont.continuousAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (θ, v)) ⟨mem_univ _, hv⟩)).comp
      (f := fun θ' : ℝ => (θ', v)) (by fun_prop)
  refine
    h1.continuousWithinAt.mem_closure (s :=
      Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t) / 2 ^ n) t') ?_ fun θ' h' =>
      ray_strip0 L h' hv
  rw [closure_union, closure_Ioo (by linarith), closure_Ioo (by linarith)]; exact hθ

/-- **The lift.** `A` is a set in the closed strip, the arc `(u, u')` consists of angles of the
strip. -/
theorem lift (L : Lv c n t t' y y' K) {i : ℕ} (hi : i < n) {A : Set ℂ} {z z' : ℂ} {u u' : ℝ}
    (R : Rg2 c ((f c)^[i] '' A) z z' (2 ^ i * u) (2 ^ i * u'))
    (hu : ∀ θ ∈ Ioo u u', θ ∈ Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t) / 2 ^ n) t') :
    ∃ W, IsPreconnected W ∧ W ⊆ Sec' (Rb c) n y y' t t' ∧ (f c)^[i] '' W = Rgn c ((f c)^[i] '' A)
        z z' (2 ^ i * u) (2 ^ i * u') ∧ (∀ θ ∈ Ioo u u', ∀ v, 0 < v → Rb c θ v ∈ W) ∧
      ∀ (m : ℕ) (α : ℝ) (p : ℂ), Ld (Rb c) α p → (∀ θ ∈ Ioo u u', Rb c (2 ^ m * θ)
          1 ∈ closure (Sec' (Rb c) n y y' t t')) → Rb c α 1 ∈ closure (Sec' (Rb c) n y y' t t')
          → (∀ θ ∈ Ioo u u', ∀ k : ℤ, 2 ^ m * θ ≠ α + k) →
        ∀ w ∈ W, (f c)^[m] w ∉ ry (Rb c) p α := by
  obtain ⟨Φ, b, ε, N, X₁⟩ := L.X
  have X := L.dyn
  have q : (0 : ℝ) < 2 ^ i := by positivity
  have huu : u < u' := lt_of_mul_lt_mul_left R.lt q.le
  set W := Rgn c ((f c)^[i] '' A) z z' (2 ^ i * u) (2 ^ i * u') with hW
  have hinj := X₁.inj_i hi
  -- the angles of the arc of `W`
  have arc : ∀ φ ∈ Ioo (2 ^ i * u) (2 ^ i * u'), ∃ θ ∈ Ioo u u', φ = 2 ^ i * θ :=
      fun φ hφ => ⟨φ / 2 ^ i, ⟨by rw [lt_div_iff₀ q]; linarith [hφ.1],
      by rw [div_lt_iff₀ q]; linarith [hφ.2]⟩, by field_simp⟩
  -- two rays of the closed strip with one image under `f^i` are equal
  have same : ∀ θ α : ℝ, Rb c θ 1 ∈ closure (Sec' (Rb c) n y y' t t') → Rb c α 1 ∈ closure (Sec'
      (Rb c) n y y' t t') → ∀ k : ℤ, 2 ^ i * θ = 2 ^ i * α + k → ∃ k' : ℤ, θ = α + k' :=
      fun θ α h1 h2 k e => by
    have h3 := hinj h1 h2 (by rw [X.step_iter _ _ _ one_pos, X.step_iter _ _ _ one_pos, e,
        X.add _ _ (by positivity)])
    exact ((X.inj _ _ _ _ one_pos one_pos).1 h3.symm).2
  have avoid : ∀ (m : ℕ) (α : ℝ) (p : ℂ), Ld (Rb c) α p → (∀ θ ∈ Ioo u u', Rb c (2 ^ m * θ)
      1 ∈ closure (Sec' (Rb c) n y y' t t')) → Rb c α 1 ∈ closure (Sec' (Rb c) n y y' t t')
      → (∀ θ ∈ Ioo u u', ∀ k : ℤ, 2 ^ m * θ ≠ α + k) →
      ∀ w ∈ W, (f c)^[m] w ∉ ry (Rb c) ((f c)^[i] p) (2 ^ i * α) := fun m α p l h1 h2 h3 w hw => by
    refine R.pre m (X.ld_iter l i) (fun φ hφ k e => ?_) hw
    obtain ⟨θ, hθ, rfl⟩ := arc φ hφ
    obtain ⟨k', hk'⟩ := same _ _ (h1 θ hθ) h2 k (by linear_combination e)
    exact h3 θ hθ k' hk'
  -- `W` is in the strip `i`
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have four : ∀ α, α = t ∨ α = t' ∨ α = t + (t' - t) / 2 ^ n ∨ α = t' - (t' - t) / 2 ^ n → ∀ θ ∈
      Ioo u u', ∀ k : ℤ, 2 ^ 0 * θ ≠ α + k := fun α hα θ hθ k e => by
    rw [pow_zero, one_mul] at e
    have hθ' := hu θ hθ
    have hk1 : (-1 : ℝ) < k := by rcases hα with rfl | rfl | rfl | rfl <;> rcases hθ' with h | h
        <;> linarith [h.1, h.2]
    have hk2 : (k : ℝ) < 1 := by rcases hα with rfl | rfl | rfl | rfl <;> rcases hθ' with h | h
        <;> linarith [h.1, h.2]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    rw [Int.cast_zero, add_zero] at e
    rcases hα with rfl | rfl | rfl | rfl <;> rcases hθ' with h | h <;> linarith [h.1, h.2]
  have h4c : ∀ α, α = t ∨ α = t' ∨ α = t + (t' - t) / 2 ^ n ∨ α = t' - (t' - t) / 2 ^ n → Rb c α 1
      ∈ closure (Sec' (Rb c) n y y' t t') := fun α hα => four_clos L (by
    rcases hα with rfl | rfl | rfl | rfl
    exacts [Or.inl ⟨le_rfl, by linarith⟩, Or.inr ⟨by linarith, le_rfl⟩, Or.inl ⟨by linarith,
        le_rfl⟩, Or.inr ⟨le_rfl, by linarith⟩]) one_pos
  have h0 : ∀ θ ∈ Ioo u u', Rb c (2 ^ 0 * θ) 1 ∈ closure (Sec' (Rb c) n y y' t t') :=
      fun θ hθ => by rw [pow_zero, one_mul]; exact subset_closure (ray_strip0 L (hu θ hθ) one_pos)
  have hdis : ∀ α p, Ld (Rb c) α p → (α = t ∨ α = t' ∨ α = t + (t' - t) / 2 ^ n ∨ α =
      t' - (t' - t) / 2 ^ n) → Disjoint W (ry (Rb c) ((f c)^[i] p) (2 ^ i * α)) :=
      fun α p l hα => disjoint_left.2 fun w hw => avoid 0 α p l h0 (h4c α hα) (four α hα) w hw
  have hm : (u + u') / 2 ∈ Ioo u u' := ⟨by linarith, by linarith⟩
  have hWS : W ⊆ Sp c n t t' y y' i := by
    refine L.strip_sub isPreconnected_connectedComponentIn ⟨Rb c (2 ^ i * ((u + u') / 2)) 1,
        R.ray_in ⟨mul_lt_mul_of_pos_left hm.1 q, mul_lt_mul_of_pos_left hm.2 q⟩ one_pos, ?_⟩
        (hdis _ _ L.A.C.land (Or.inl rfl)) (hdis _ _ L.A.C.land' (Or.inr (Or.inl rfl)))
      (hdis _ _ L.A.l₃ (Or.inr (Or.inr (Or.inl rfl)))) (hdis _ _ L.A.l₄ (Or.inr (Or.inr (Or.inr
          rfl))))
    refine ⟨Rb c ((u + u') / 2) (1 / 2 ^ i), ray_strip0 L (hu _ hm) (by positivity), ?_⟩
    rw [X.step_iter _ _ _ (by positivity)]; congr 1; field_simp
  -- the inverse of `f^i` on the strip
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv X₁.sec'_open (Pseudo.f_iter_diff c
      i).differentiableOn (hinj.mono subset_closure)
  refine ⟨σ '' W, isPreconnected_connectedComponentIn.image σ (s2.continuousOn.mono hWS), ?_, ?_,
      fun θ hθ v hv => ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact s3 (hWS hw)
  · rw [image_image]; exact (image_congr fun w hw => s4 w (hWS hw)).trans (image_id' W)
  · refine ⟨_, R.ray_in (θ := 2 ^ i * θ) (v := 2 ^ i * v) ⟨mul_lt_mul_of_pos_left hθ.1 q,
      mul_lt_mul_of_pos_left hθ.2 q⟩ (by positivity), ?_⟩
    rw [← X.step_iter _ _ _ hv]; exact s5 _ (ray_strip0 L (hu θ hθ) hv)
  · rintro m α p l h1 h2 h3 _ ⟨w, hw, rfl⟩ h4
    have h5 := X.map_ry i h4
    rw [iter_add, Nat.add_comm, ← iter_add, s4 w (hWS hw)] at h5
    exact avoid m α p l h1 h2 h3 w hw h5

/-! ## 3. The sides of a petal -/

/-- the points of the tree in the strip `i` are in the petal -/
lemma tre_strip (L : Lv c n t t' y y' K) {E : Set ℂ} {N i₀ i : ℕ} (hNn : N ∣ n)
    (hE : E ⊆ fill c) (hi : i < n) (hii : i % N = i₀ % N) {z : ℂ}
    (hz : z ∈ Tre c n t t' y y' N i₀ E) (hzs : z ∈ Sp c n t t' y y' i) :
    z ∈ (f c)^[i] '' K := by
  obtain ⟨w, hw, rfl⟩ := hzs
  by_contra hcon
  obtain ⟨m, hm⟩ := exit L hw (Gr.fill_iter i (hE hz.1)) fun h => hcon ⟨w, h, rfl⟩
  obtain ⟨d, rfl⟩ := hNn
  refine hz.2 (d * m) i hi hii ⟨_, hm, ?_⟩
  rw [iter_add, iter_add, show i + N * d * m = d * m * N + i by ring]

/-- the end `d` of the level -/
def en (t t' : ℝ) (d : Bool) : ℝ := if d then t' else t

/-- the digits of a level -/
lemma en_int (L : Lv c n t t' y y' K) (e : Bool) :
    ∃ A : ℤ, ∀ x, 2 ^ n * hh (en t t' e) n x = x + A :=
  by
  obtain ⟨A, hA⟩ := L.A.C.per; obtain ⟨B, hB⟩ := L.A.C.per'
  cases e
  · exact
      ⟨A, fun x => by
        simp only [en, hh, Bool.false_eq_true, ite_false]; field_simp
        linarith⟩
  · exact ⟨B, fun x => by simp only [en, hh, ite_true]; field_simp; linarith⟩

lemma en_mem (L : Lv c n t t' y y' K) (e : Bool) {x : ℝ} (hx : x ∈ Ioo t t') :
    hh (en t t' e) n x ∈ Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t) / 2 ^ n) t' :=
  by
  cases e
  exacts [Or.inl (hh_in L hx).1, Or.inr (hh_in L hx).2]

lemma en_icc (L : Lv c n t t' y y' K) (e : Bool) {x : ℝ} (hx : x ∈ Icc t t') :
    hh (en t t' e) n x ∈ Icc t t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have h1 := hh_le (a := en t t' e) n hx.1; have h2 := hh_le (a := en t t' e) n hx.2
  have e1 : hh t n t' = t + (t' - t) / 2 ^ n := rfl
  have e2 : hh t' n t = t' - (t' - t) / 2 ^ n := by unfold hh; ring
  cases e <;>
        simp only [en, Bool.false_eq_true, ite_false, ite_true, hh_self, e1,
          e2] at h1 h2 ⊢ <;>
      constructor <;>
    linarith

/-- an angle between two values of a contraction is a value -/
lemma hh_ex (a : ℝ) (m : ℕ) {x x' θ : ℝ} (h : θ ∈ Ioo (hh a m x) (hh a m x')) :
    ∃ σ ∈ Ioo x x', θ = hh a m σ :=
  by
  have q : (0 : ℝ) < 2 ^ m := by positivity
  have e : θ = hh a m (a + 2 ^ m * (θ - a)) := by unfold hh; field_simp; ring
  have mi : ∀ {u w : ℝ}, hh a m u < hh a m w → u < w := fun {u w} h =>
    lt_of_not_ge fun h' => absurd (hh_le m h') (not_le.2 h)
  rw [e] at h; exact ⟨_, ⟨mi h.1, mi h.2⟩, e⟩

/-- rays that end in `K`, contracted -/
lemma en_land (L : Lv c n t t' y y' K) (e : Bool) {x : ℝ} (hx : x ∈ Icc t t') {p : ℂ}
    (hp : p ∈ K) (l : Ld (Rb c) x p) : ∃ p' ∈ K, Ld (Rb c) (hh (en t t' e) n x) p' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  obtain ⟨A, hA⟩ := en_int L e
  obtain ⟨p', h1, h2⟩ := pow_ld L.dyn n (L.dyn.ld_add A l)
  have q : (0 : ℝ) < 2 ^ n := by positivity
  rw [← hA x, mul_div_cancel_left₀ _ q.ne'] at h2
  refine ⟨p', K_back L ?_ (by rwa [h1]), h2⟩
  have h3 :
    hh (en t t' e) n x ∈ Icc t (t + (t' - t) / 2 ^ n) ∪ Icc (t' - (t' - t) / 2 ^ n) t' :=
    by
    have g1 := hh_le (a := en t t' e) n hx.1; have g2 := hh_le (a := en t t' e) n hx.2
    have e1 : hh t n t' = t + (t' - t) / 2 ^ n := rfl
    have e2 : hh t' n t = t' - (t' - t) / 2 ^ n := by unfold hh; ring
    cases e <;>
      simp only [en, Bool.false_eq_true, ite_false, ite_true, hh_self, e1, e2] at g1 g2 ⊢
    exacts [Or.inl ⟨g1, g2⟩, Or.inr ⟨g1, g2⟩]
  exact
    isClosed_closure.mem_of_tendsto h2
      (by filter_upwards [self_mem_nhdsWithin] with v hv using four_clos L h3 hv)

/-- a good arc: `r` turns lead to the side `d`, always in the strip; the two rays end in `K`
-/
structure Ga (c : ℂ) (n : ℕ) (t t' : ℝ) (K : Set ℂ) (d : Bool) (r : ℕ) (u u' : ℝ) :
    Prop where
  lt : u < u'
  mem : u ∈ Icc t t'
  mem' : u' ∈ Icc t t'
  land : ∃ p ∈ K, Ld (Rb c) u p
  land' : ∃ p ∈ K, Ld (Rb c) u' p
  str :
    ∀ q ≤ r,
      ∀ θ ∈ Ioo u u',
        ∃ φ ∈ Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t) / 2 ^ n) t',
          ∃ a : ℤ, 2 ^ (n * q) * θ = φ + a
  onto :
    ∃ a : ℤ,
      2 ^ (n * r) * u = hh (en t t' d) n t + a ∧ 2 ^ (n * r) * u' = hh (en t t' d) n t' + a

lemma ga_zero (L : Lv c n t t' y y' K) (d : Bool) :
    Ga c n t t' K d 0 (hh (en t t' d) n t) (hh (en t t' d) n t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  refine
    ⟨hh_lt n n2, en_icc L d ⟨le_rfl, n2.le⟩, en_icc L d ⟨n2.le, le_rfl⟩,
      en_land L d ⟨le_rfl, n2.le⟩ L.I.ymem L.A.C.land,
      en_land L d ⟨n2.le, le_rfl⟩ L.I.ymem L.A.C.land', fun q hq θ hθ => ?_, 0, by simp, by
      simp⟩
  obtain ⟨σ, hσ, rfl⟩ := hh_ex _ _ hθ
  obtain rfl : q = 0 := by omega
  exact ⟨_, en_mem L d hσ, 0, by simp⟩

lemma ga_succ (L : Lv c n t t' y y' K) {d : Bool} {r : ℕ} {u u' : ℝ}
    (h : Ga c n t t' K d r u u') (e : Bool) :
    Ga c n t t' K d (r + 1) (hh (en t t' e) n u) (hh (en t t' e) n u') :=
  by
  obtain ⟨A, hA⟩ := en_int L e
  obtain ⟨p, hp, l⟩ := h.land; obtain ⟨p', hp', l'⟩ := h.land'
  have e1 :
    ∀ q x,
      2 ^ (n * (q + 1)) * hh (en t t' e) n x =
        2 ^ (n * q) * x + ((2 ^ (n * q) * A : ℤ) : ℝ) :=
    fun q x => by rw [mul_add, mul_one, pow_add, mul_assoc, hA]; push_cast; ring
  refine
    ⟨hh_lt n h.lt, en_icc L e h.mem, en_icc L e h.mem', en_land L e h.mem hp l,
      en_land L e h.mem' hp' l', fun q hq θ hθ => ?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := hh_ex _ _ hθ
    rcases q with _ | q
    · exact ⟨_, en_mem L e ⟨h.mem.1.trans_lt hσ.1, hσ.2.trans_le h.mem'.2⟩, 0, by simp⟩
    · obtain ⟨φ, hφ, a, ha⟩ := h.str q (by omega) σ hσ
      exact ⟨φ, hφ, a + 2 ^ (n * q) * A, by rw [e1, ha]; push_cast; ring⟩
  · obtain ⟨a, h1, h2⟩ := h.onto
    exact ⟨a + 2 ^ (n * r) * A, by rw [e1, h1]; push_cast; ring, by rw [e1, h2]; push_cast; ring⟩

/-- `f^i` stretches the angles of a side to less than a turn -/
lemma ga_width (L : Lv c n t t' y y' K) {d : Bool} {r : ℕ} {u u' : ℝ}
    (h : Ga c n t t' K d r u u') {i : ℕ} (hi : i < n) : 2 ^ i * u' < 2 ^ i * u + 1 :=
  by
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨a, h1, h2⟩ := h.onto
  have h3 : 2 ^ (n * r) * (u' - u) = (t' - t) / 2 ^ n :=
    by
    have : hh (en t t' d) n t' - hh (en t t' d) n t = (t' - t) / 2 ^ n := by unfold hh; ring
    linarith
  have h4 : u' - u ≤ (t' - t) / 2 ^ n :=
    by
    have h5 : (1 : ℝ) ≤ 2 ^ (n * r) := one_le_pow₀ (by norm_num)
    nlinarith [h.lt]
  have h6 := mul_le_mul_of_nonneg_left h4 q.le
  have g1 := L.two_le_gp hi
  have g2 : gp t t' i < 1 := Lv.gp_lt i
  have g3 := L.δ_pos i
  linarith

/-- **A good arc gives a side of the petal for the preimage of the tree.** -/
theorem ga_side (L : Lv c n t t' y y' K) {E : Set ℂ} {N i₀ i : ℕ} (hNn : N ∣ n) (hE : E ⊆ fill c)
    (hi : i < n) (hii : i % N = i₀ % N) {d : Bool} {r : ℕ} {u u' : ℝ} (h : Ga c n t t' K d r u u') :
    Side c ((f c)^[i] '' K) ((f c)^[n * r] ⁻¹' Tre c n t t' y y' N i₀ E) (2 ^ i * u) (2 ^ i * u')
        := by
  obtain ⟨Φ, b, ε, N₁, X₁⟩ := L.X
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have X := L.dyn
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨p, hp, l⟩ := h.land; obtain ⟨p', hp', l'⟩ := h.land'
  have R := petal_rg2 L hi (mem_image_of_mem _ hp) (mem_image_of_mem _ hp') (X.ld_iter l i)
      (X.ld_iter l' i) (mul_lt_mul_of_pos_left h.lt q) (ga_width L h hi)
  refine ⟨R.lt, R.lt1, _, R.hz, _, R.hz', R.l, R.l', disjoint_left.2 fun z hz hzR => ?_⟩
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := lift L hi R fun θ hθ => by
    obtain ⟨φ, hφ, a, ha⟩ := h.str 0 (Nat.zero_le _) θ hθ
    rw [mul_zero, pow_zero, one_mul] at ha
    have g1 : t < θ := h.mem.1.trans_lt hθ.1; have g2 : θ < t' := hθ.2.trans_le h.mem'.2
    have k1 : (-1 : ℝ) < a := by rcases hφ with h | h <;> linarith [h.1, h.2]
    have k2 : (a : ℝ) < 1 := by rcases hφ with h | h <;> linarith [h.1, h.2]
    have k1 : (-1 : ℤ) < a := by exact_mod_cast k1
    have k2 : a < (1 : ℤ) := by exact_mod_cast k2
    obtain rfl : a = 0 := by omega
    rw [ha]; simpa using hφ
  -- the images under `f^{nq}` stay in the strip
  have hm : (u + u') / 2 ∈ Ioo u u' := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  have hst : ∀ q ≤ r, ∀ w ∈ W, (f c)^[n * q] w ∈ Sec' (Rb c) n y y' t t' := fun q hq => by
    have ray : ∀ θ ∈ Ioo u u', ∀ v, 0 < v → Rb c (2 ^ (n * q) * θ) v ∈ Sec' (Rb c) n y y' t t' :=
        fun θ hθ v hv => by
      obtain ⟨φ, hφ, a, ha⟩ := h.str q hq θ hθ
      rw [ha, X.add _ _ hv]; exact ray_strip0 L hφ hv
    have dis : ∀ α p, Ld (Rb c) α p → α ∈ Icc t t' → α ∈ Icc t (t + (t' - t) / 2 ^ n)
        ∪ Icc (t' - (t' - t) / 2 ^ n) t' → α ∉ Ioo t (t + (t' - t) / 2 ^ n) ∪ Ioo (t' - (t' - t)
        / 2 ^ n) t' →
        Disjoint ((f c)^[n * q] '' W) (ry (Rb c) ((f c)^[0] p) (2 ^ 0 * α)) := fun α p l hα h1 h2
            => by
      rw [pow_zero, one_mul, Function.iterate_zero, id]
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      refine w5 _ α p l (fun θ hθ => subset_closure (ray θ hθ 1 one_pos)) (four_clos L h1 one_pos)
          (fun θ hθ k e => ?_) w hw
      obtain ⟨φ, hφ, a, ha⟩ := h.str q hq θ hθ
      have e' : φ = α + ((k - a : ℤ) : ℝ) := by push_cast; linarith
      have hφ' : φ ∈ Ioo t t' := by rcases hφ with h | h <;> constructor <;> linarith [h.1, h.2]
      have k1 : (-1 : ℝ) < ((k - a : ℤ) : ℝ) := by linarith [hα.2, hφ'.1]
      have k2 : ((k - a : ℤ) : ℝ) < 1 := by linarith [hα.1, hφ'.2]
      have k1 : (-1 : ℤ) < k - a := by exact_mod_cast k1
      have k2 : k - a < (1 : ℤ) := by exact_mod_cast k2
      rw [show k - a = 0 by omega, Int.cast_zero, add_zero] at e'
      exact h2 (e' ▸ hφ)
    have h1 := L.strip_sub (i := 0) (w1.image _ (Pseudo.f_iter_diff c (n *
        q)).continuous.continuousOn) ⟨Rb c (2 ^ (n * q) * ((u + u') / 2)) (2 ^ (n * q) * 1), ⟨_,
        w4 _ hm 1 one_pos, X.step_iter _ _ _ one_pos⟩, by
        rw [Sp, Function.iterate_zero, image_id]; exact ray _ hm _ (by positivity)⟩
      (dis t y L.A.C.land ⟨le_rfl, n2.le⟩ (Or.inl ⟨le_rfl, by linarith⟩) (by rintro (h | h)
          <;> linarith [h.1, h.2])) (dis t' y L.A.C.land' ⟨n2.le, le_rfl⟩ (Or.inr ⟨by linarith,
          le_rfl⟩) (by rintro (h | h) <;> linarith [h.1, h.2]))
      (dis _ y' L.A.l₃ ⟨by linarith, by linarith⟩ (Or.inl ⟨by linarith, le_rfl⟩) (by rintro (h |
          h) <;> linarith [h.1, h.2])) (dis _ y' L.A.l₄ ⟨by linarith, by linarith⟩
          (Or.inr ⟨le_rfl, by linarith⟩) (by rintro (h | h) <;> linarith [h.1, h.2]))
    intro w hw
    have := h1 (mem_image_of_mem _ hw); rwa [Sp, Function.iterate_zero, image_id] at this
  -- the point is in the petal
  obtain ⟨w, hw, rfl⟩ : z ∈ (f c)^[i] '' W := by rw [w3]; exact hzR
  have e : (f c)^[n * r] ((f c)^[i] w) = (f c)^[i] ((f c)^[n * r] w) := by rw [iter_add, iter_add,
      Nat.add_comm]
  rw [mem_preimage, e] at hz
  obtain ⟨k, hk, hk'⟩ := tre_strip L hNn hE hi hii hz (mem_image_of_mem _ (hst r le_rfl w hw))
  have h1 : (f c)^[n * r] w ∈ K := by rw [← X₁.inj_i hi (X₁.cl hk)
      (subset_closure (hst r le_rfl w hw)) hk']; exact hk
  have h2 : ∀ q ≤ r, (f c)^[n * (r - q)] w ∈ K := fun q hq => by
    induction q with
    | zero => exact h1
    | succ q ih =>
      refine K_back L (subset_closure (hst _ (by omega) w hw)) ?_
      rw [iter_add, show n + n * (r - (q + 1)) = n * (r - q)
        by rw [show r - q = r - (q + 1) + 1 by omega]; ring]; exact ih (by omega)
  have h3 := h2 r le_rfl
  rw [Nat.sub_self, mul_zero] at h3
  exact connectedComponentIn_subset _ _ (w3 ▸ mem_image_of_mem _ hw : (f c)^[i] w ∈ Rgn c ((f
      c)^[i] '' K) ((f c)^[i] p) ((f c)^[i] p') (2 ^ i * u) (2 ^ i * u')) (Or.inl ⟨w, h3, rfl⟩)

lemma sd_eq (n : ℕ) (t t' : ℝ) (i : ℕ) (d : Bool) :
    sd n t t' i d = (2 ^ i * hh (en t t' d) n t, 2 ^ i * hh (en t t' d) n t') := by
  cases d <;> simp [sd, en, hh_self]

/-- D1: `N' = 2n` -/
def WaveSide : Prop :=
  ∀ (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (K E : Set ℂ) (M i₀ : ℕ),
    Lv c n t t' y y' K →
      0 < M →
        M ∣ n →
          E ⊆ fill c →
            ∀ T,
              T = Tre c n t t' y y' M i₀ E →
                ∀ i < n,
                  i % M = i₀ % M →
                    ∀ d,
                      ∀ I,
                        I = sd n t t' i d →
                          Side c ((f c)^[i] '' K) T I.1 I.2 ∧
                            ∃ X Y : ℝ × ℝ,
                              I.1 ≤ X.1 ∧
                                X.2 ≤ Y.1 ∧
                                  Y.2 ≤ I.2 ∧
                                    Onto (2 * n) X I ∧
                                      Onto (2 * n) Y I ∧
                                        Side c ((f c)^[i] '' K) ((f c)^[2 * n] ⁻¹' T) X.1
                                            X.2 ∧
                                          Side c ((f c)^[i] '' K) ((f c)^[2 * n] ⁻¹' T) Y.1
                                            Y.2

/-- **The sides of a petal, and the two sides for the preimage in each of them.** -/
theorem waveSide : WaveSide := fun c n t t' y y' K E M i₀ L _ hMn hE T hT i hi hii d I hI =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have q : (0 : ℝ) < 2 ^ i := by positivity
  subst hT; rw [hI, sd_eq]
  have g0 := ga_zero L d
  have gX := ga_succ L (ga_succ L g0 false) d
  have gY := ga_succ L (ga_succ L g0 true) d
  have on :
    ∀ {u u' : ℝ},
      Ga c n t t' K d (0 + 1 + 1) u u' →
        Onto (2 * n) (2 ^ i * u, 2 ^ i * u')
          (2 ^ i * hh (en t t' d) n t, 2 ^ i * hh (en t t' d) n t') :=
    fun {u u'} h => by
    obtain ⟨a, h1, h2⟩ := h.onto
    rw [show n * (0 + 1 + 1) = 2 * n by ring] at h1 h2
    refine ⟨2 ^ i * a, ?_, ?_⟩
    · push_cast
      linear_combination 2 ^ i * h1
    · push_cast
      linear_combination 2 ^ i * h2
  have hs := fun {u u' : ℝ} (h : Ga c n t t' K d (0 + 1 + 1) u u') =>
    ga_side L (N := M) (i₀ := i₀) (E := E) hMn hE hi hii h
  rw [show n * (0 + 1 + 1) = 2 * n by ring] at hs
  refine
    ⟨by simpa using ga_side L (N := M) (i₀ := i₀) (E := E) hMn hE hi hii g0, _, _, ?_, ?_,
      ?_, on gX, on gY, hs gX, hs gY⟩
  · exact mul_le_mul_of_nonneg_left (hh_le n (en_icc L false g0.mem).1) q.le
  · refine mul_le_mul_of_nonneg_left (hh_le n ?_) q.le
    have h1 := hh_le (a := t) n g0.mem'.2; have h2 := hh_le (a := t') n g0.mem.1
    have e1 : hh t n t' = t + (t' - t) / 2 ^ n := rfl
    have e2 : hh t' n t = t' - (t' - t) / 2 ^ n := by unfold hh; ring
    simp only [en, Bool.false_eq_true, ite_false, ite_true] at h1 h2 ⊢; linarith
  · exact mul_le_mul_of_nonneg_left (hh_le n (en_icc L true g0.mem').2) q.le
end

end MLC.Wv
