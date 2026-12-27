/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvB

/-! # Waves, III: the chain

Package W4, part C (hand proofs: `notes-review/W4-blueprint.md`). `L` is the level `N` with the
angles `t < t'` and `g = f^P`; `v` with the angles `s < s'` is the next center, fixed by `g`.
`h₀ = hh t P`, `h₁ = hh t' P` are the contractions to `t`, `t'` by `2^{-P}`.
* `two`: if two rays `θ < θ'` land at `w`, with `c` in the sector, then `h₀ θ'`, `h₁ θ` land at
  one preimage of `w` in the strip, `h₀ θ`, `h₁ θ'` at the other one;
* `cross`: four rays in cyclic order do not land alternately at two points;
* `marks`: the chain of preimages of `v` with their rays;
* `pos`: words that begin with many equal digits are behind the first places of the chain. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- the contraction to `a` by `2^{-m}` -/
def hh (a : ℝ) (m : ℕ) (x : ℝ) : ℝ := a + (x - a) / 2 ^ m

lemma hh_hh (a : ℝ) (m k : ℕ) (x : ℝ) : hh a m (hh a k x) = hh a (m + k) x := by
  unfold hh; rw [pow_add]; field_simp; ring
lemma hh_zero (a x : ℝ) : hh a 0 x = x := by simp [hh]
lemma hh_lt {a x x' : ℝ} (m : ℕ) (h : x < x') : hh a m x < hh a m x' := by unfold hh; gcongr
lemma hh_le {a x x' : ℝ} (m : ℕ) (h : x ≤ x') : hh a m x ≤ hh a m x' := by unfold hh; gcongr
lemma hh_self (a : ℝ) (m : ℕ) : hh a m a = a := by simp [hh]

/-! ## 1. Two points do not cross -/

/-- **Four rays in cyclic order do not land alternately at two points.** -/
lemma cross {r : ℝ → ℝ → ℂ} {F : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r F P g)
    (hJ : Fib.Janiszewski) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) {a b a' b' : ℝ}
    (h1 : a < b) (h2 : b < a') (h3 : a' < b') (h4 : b' < a + 1) (l1 : Ld r a p)
    (l2 : Ld r b q) (l3 : Ld r a' p) (l4 : Ld r b' q) : False :=
  by
  refine
    X.sep hJ l1 l3 (X.ray_ne hp) (by linarith) (by linarith) (α := b) (β := b') ⟨h1, h2⟩
      ⟨h3, h4⟩ one_pos one_pos (X.pair_conn l2 l4)
      (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
      (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)) ?_
  rintro z (hz | hz) (h | h)
  exacts [disjoint_left.1 (X.ry_disj hp hq l1 l2 hne) h hz,
    disjoint_left.1 (X.ry_disj hp hq l3 l2 hne) h hz,
    disjoint_left.1 (X.ry_disj hp hq l1 l4 hne) h hz,
    disjoint_left.1 (X.ry_disj hp hq l3 l4 hne) h hz]

/-- a larger arc has the larger sector -/
lemma sec_grow {r : ℝ → ℝ → ℂ} {F : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r F P g)
    (hJ : Fib.Janiszewski) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F) {a b a' b' : ℝ} (h1 : a' ≤ a)
    (h2 : a < b) (h3 : b ≤ b') (h4 : b' < a' + 1) (l1 : Ld r a p) (l2 : Ld r b p)
    (l3 : Ld r a' q) (l4 : Ld r b' q) : Sec r p a b ⊆ Sec r q a' b' :=
  by
  have hpS : p ∉ Sec r p a b := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
  have hm : (a + b) / 2 ∈ Ioo a b :=
    ⟨by linarith, by linarith⟩
      -- a ray at `q` with an angle outside of the arc
  have key : ∀ θ, Ld r θ q → b ≤ θ → θ ≤ a + 1 → Disjoint (ry r q θ) (Sec r p a b) :=
    fun θ l e1 e2 =>
    by
    have h5 : ∀ u, 0 < u → r θ u ∉ Sec r p a b := fun u hu h =>
      by
      obtain ⟨k, k1, k2⟩ := X.angle_sec hJ hp h2 (by linarith) l1 l2 hu h
      have h6 : (-1 : ℝ) < k := by linarith
      have h7 : (k : ℝ) < 0 := by linarith
      have h6 : (-1 : ℤ) < k := by exact_mod_cast h6
      have h7 : k < (0 : ℤ) := by exact_mod_cast h7
      omega
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz with rfl | ⟨u, hu, rfl⟩
    · by_cases e : z = p
      · exact hpS (e ▸ hz')
      · refine
          h5 1 one_pos
            (comp_sub (X.avoid hp (by linarith) hm one_pos) (X.ry_conn l) (fun w hw h => ?_)
              (Or.inl rfl) hz' (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
        rcases h with h | h
        exacts [disjoint_left.1 (X.ry_disj hq hp l l1 e) hw h,
          disjoint_left.1 (X.ry_disj hq hp l l2 e) hw h]
    · exact h5 u hu hz'
  have k1 := key (a' + 1) (by simpa using X.ld_add 1 l3) (by linarith) (by linarith)
  rw [show a' + 1 = a' + ((1 : ℤ) : ℝ) by push_cast; ring, X.ry_add] at k1
  refine
    comp_sub (X.avoid hq h4 (θ := (a' + b') / 2) ⟨by linarith, by linarith⟩ one_pos)
      isPreconnected_connectedComponentIn (fun z hz h => ?_)
      (X.mem_sec hp h2 (by linarith) hm one_pos)
      (X.mem_sec hq (by linarith) h4 ⟨by linarith [hm.1], by linarith [hm.2]⟩ one_pos)
  rcases h with h | h
  exacts [disjoint_left.1 k1 h hz, disjoint_left.1 (key b' l4 h3 (by linarith)) h hz]

/-! ## 2. The two preimages in the strip -/

variable {c y y' v v' : ℂ} {P m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}

/-- a preimage of a landing ray lands -/
lemma pow_ld {F : Set ℂ} {r : ℝ → ℝ → ℂ} {g : ℂ → ℝ} (X : Dyn r F (f c) g) (m : ℕ) :
    ∀ {u : ℝ} {w : ℂ}, Ld r u w → ∃ p, (f c)^[m] p = w ∧ Ld r (u / 2 ^ m) p := by
  induction m with
  | zero => exact fun {u w} h => ⟨w, rfl, by simpa using h⟩
  | succ m ih =>
    intro u w h
    obtain ⟨p, h1, h2⟩ := ih h
    obtain ⟨q, h3, h4⟩ := Gr.half_ld X h2
    exact ⟨q, by rw [Function.iterate_succ_apply, h3, h1], by rwa [pow_succ, ← div_div]⟩

lemma nums (L : Lv c P t t' y y' K) :
    0 < t ∧ t < t' ∧ t' < 1 ∧ 0 < (t' - t) / 2 ^ P ∧ 2 * ((t' - t) / 2 ^ P) < t' - t :=
  Pb.num L.A

/-- the images of the angles are in the two arcs -/
lemma hh_in (_L : Lv c P t t' y y' K) {x : ℝ} (hx : x ∈ Ioo t t') :
    hh t P x ∈ Ioo t (t + (t' - t) / 2 ^ P) ∧ hh t' P x ∈ Ioo (t' - (t' - t) / 2 ^ P) t' :=
  by
  have p : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : 0 < (x - t) / 2 ^ P := div_pos (by linarith [hx.1]) p
  have h2 : (x - t) / 2 ^ P < (t' - t) / 2 ^ P := by have := hx.2; gcongr
  have h3 : 0 < (t' - x) / 2 ^ P := div_pos (by linarith [hx.2]) p
  have h4 : (t' - x) / 2 ^ P < (t' - t) / 2 ^ P := by have := hx.1; gcongr
  have e : (x - t') / 2 ^ P = -((t' - x) / 2 ^ P) := by ring
  unfold hh; rw [e]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma hh_ioo (L : Lv c P t t' y y' K) {x : ℝ} (hx : x ∈ Ioo t t') :
    hh t P x ∈ Ioo t t' ∧
      hh t' P x ∈ Ioo t t' ∧ hh t P x < hh t' P x ∧ hh t P x < x ∧ x < hh t' P x :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  obtain ⟨h1, h2⟩ := hh_in L hx
  have p : (1 : ℝ) < 2 ^ P := one_lt_pow₀ one_lt_two L.hn.ne'
  have h3 : (x - t) / 2 ^ P < x - t := div_lt_self (by linarith [hx.1]) p
  have h4 : (t' - x) / 2 ^ P < t' - x := div_lt_self (by linarith [hx.2]) p
  have e : (x - t') / 2 ^ P = -((t' - x) / 2 ^ P) := by ring
  refine
    ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨by linarith [h2.1], h2.2⟩, by linarith [h1.2, h2.1], by
      unfold hh; linarith, by unfold hh; rw [e]; linarith⟩

/-- the landing point of a ray in the strip is in the closed strip -/
lemma land_clos (L : Lv c P t t' y y' K) {x : ℝ} (hx : x ∈ Ioo t t') {p : ℂ} :
    (Ld (Rb c) (hh t P x) p → p ∈ closure (Sec' (Rb c) P y y' t t')) ∧
      (Ld (Rb c) (hh t' P x) p → p ∈ closure (Sec' (Rb c) P y y' t t')) :=
  by
  obtain ⟨h1, h2⟩ := hh_in L hx
  exact
    ⟨fun h =>
      mem_closure_of_tendsto h
        (by filter_upwards [self_mem_nhdsWithin] with u hu using L.A.mem_sec' h1 hu),
      fun h =>
      mem_closure_of_tendsto h
        (by filter_upwards [self_mem_nhdsWithin] with u hu using Pb.up L.A h2 hu)⟩

lemma clos_inj (L : Lv c P t t' y y' K) :
    InjOn (f c)^[P - 1] (closure (Sec' (Rb c) P y y' t t')) :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  exact X.inj_i (by have := L.hn; omega)

/-- two points of the closed strip with one image under `f^P`, and a third one -/
lemma third (L : Lv c P t t' y y' K) {p p' q : ℂ}
    (hp : p ∈ closure (Sec' (Rb c) P y y' t t'))
    (hp' : p' ∈ closure (Sec' (Rb c) P y y' t t'))
    (hq : q ∈ closure (Sec' (Rb c) P y y' t t')) (hne : p ≠ p')
    (h1 : (f c)^[P] p = (f c)^[P] p') (h2 : (f c)^[P] q = (f c)^[P] p) : q = p ∨ q = p' :=
  by
  have e : ∀ z, (f c)^[P] z = f c ((f c)^[P - 1] z) := fun z => (Pb.Ctx.f_pred L.hn z).symm
  rw [e, e] at h1 h2
  rcases Rg.f_sq.1 h2 with h | h
  · exact Or.inl (clos_inj L hq hp h)
  · refine Or.inr (clos_inj L hq hp' ?_)
    rcases Rg.f_sq.1 h1 with h' | h'
    · exact absurd (clos_inj L hp hp' h') hne
    · rw [h, h', neg_neg]

/-- **The preimages in the strip of a pair of rays around the critical value.** -/
theorem two (L : Lv c P t t' y y' K) {w : ℂ} {θ θ' : ℝ} (h1 : t < θ) (h2 : θ < θ') (h3 : θ' < t')
    (l : Ld (Rb c) θ w) (l' : Ld (Rb c) θ' w) (hcw : c ∈ Sec (Rb c) w θ θ') :
    ∃ p p', p ≠ p' ∧ p ∈ closure (Sec' (Rb c) P y y' t t') ∧ p' ∈ closure (Sec' (Rb c)
        P y y' t t') ∧ (f c)^[P] p = w ∧ (f c)^[P] p' = w ∧
      Ld (Rb c) (hh t P θ') p ∧ Ld (Rb c) (hh t' P θ) p ∧ Ld (Rb c) (hh t P θ) p' ∧ Ld (Rb c)
          (hh t' P θ') p' := by
  have X := L.dyn
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have hw : w ∈ fill c := L.A.land_K l
  have hθ : θ ∈ Ioo t t' := ⟨h1, by linarith⟩
  have hθ' : θ' ∈ Ioo t t' := ⟨by linarith, h3⟩
  have hP : (2 : ℝ) ^ P = 2 ^ (P - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel L.hn]
  have q : (0 : ℝ) < 2 ^ (P - 1) := by positivity
  obtain ⟨A, hA⟩ := L.A.C.per
  obtain ⟨B, hB⟩ := L.A.C.per'
  -- `f^{P-1}` on the angles
  have eA : ∀ x, 2 ^ (P - 1) * hh t P x = (x + A) / 2 := fun x => by
    unfold hh; rw [hP] at hA ⊢; field_simp; linarith
  have eB : ∀ x, 2 ^ (P - 1) * hh t' P x = (x + B) / 2 := fun x => by
    unfold hh; rw [hP] at hB ⊢; field_simp; linarith
  -- the four rays land
  have la : ∀ x, Ld (Rb c) x w → ∃ p, (f c)^[P] p = w ∧ Ld (Rb c) (hh t P x) p := fun x hx => by
    obtain ⟨p, a1, a2⟩ := pow_ld X P (X.ld_add A hx)
    exact ⟨p, a1, by rwa [show (x + A) / 2 ^ P = hh t P x by unfold hh; field_simp; linarith] at a2⟩
  have lb : ∀ x, Ld (Rb c) x w → ∃ p, (f c)^[P] p = w ∧ Ld (Rb c) (hh t' P x) p := fun x hx => by
    obtain ⟨p, a1, a2⟩ := pow_ld X P (X.ld_add B hx)
    exact ⟨p, a1, by rwa [show (x + B) / 2 ^ P = hh t' P x by unfold hh; field_simp; linarith]
        at a2⟩
  -- the parity
  have hodd : ¬ Even (B - A) := fun ⟨k, hk⟩ => by
    obtain ⟨i1, i2⟩ := hh_in L hθ
    have i3 := (hh_ioo L hθ).2.2.1
    have hk' : (B : ℝ) - A = k + k := by exact_mod_cast hk
    have e : (f c)^[P - 1] (Rb c (hh t P θ) 1) = (f c)^[P - 1] (Rb c (hh t' P θ) 1) := by
      rw [X.step_iter _ _ _ one_pos, X.step_iter _ _ _ one_pos, eA, eB, show (θ + B) / 2 = (θ + A)
          / 2 + k by linarith, X.add _ _ (by positivity)]
    have e2 := clos_inj L (subset_closure (L.A.mem_sec' i1 one_pos)) (subset_closure (Pb.up L.A i2
        one_pos)) e
    obtain ⟨-, j, hj⟩ := (X.inj _ _ _ _ one_pos one_pos).1 e2
    have h6 : (0 : ℝ) < j := by linarith
    have h7 : (j : ℝ) < 1 := by linarith [i1.1, i2.2]
    have h6 : 0 < j := by exact_mod_cast h6
    have h7 : j < 1 := by exact_mod_cast h7
    omega
  -- the other sector at `w`
  have l1 : Ld (Rb c) (θ + 1) w := by simpa using X.ld_add 1 l
  have hcw' : c ∉ Sec (Rb c) w θ' (θ + 1) := fun h => by
    have h5 : Sec (Rb c) w θ' (θ + 1) ⊆ Sec (Rb c) w θ θ' := comp_sub (connectedComponentIn_subset
        _ _ (X.mem_sec hw h2 (by linarith) (θ := (θ + θ') / 2) ⟨by linarith, by linarith⟩
        one_pos)) isPreconnected_connectedComponentIn (fun z hz h => connectedComponentIn_subset _
        _ hz (by
      rw [show θ + 1 = θ + ((1 : ℤ) : ℝ) by push_cast; ring, X.ry_add]; exact h.symm)) h hcw
    obtain ⟨k, k1, k2⟩ := X.angle_sec L.A.hJ hw h2 (by linarith) l l' one_pos (h5 (X.mem_sec hw
        (by linarith) (by linarith) (θ := (θ' + (θ + 1)) / 2) ⟨by linarith, by linarith⟩ one_pos))
    have h6 : (-1 : ℝ) < k := by linarith
    have h7 : (k : ℝ) < 0 := by linarith
    have h6 : (-1 : ℤ) < k := by exact_mod_cast h6
    have h7 : k < (0 : ℤ) := by exact_mod_cast h7
    omega
  have hcne : c ≠ w := fun h => by rw [h] at hcw; exact connectedComponentIn_subset _ _ hcw (Or.inl
    (Or.inl rfl))
  obtain ⟨x₁, a1, k, a2, a3, -, -⟩ := pullSec c w θ' (θ + 1) (Rb c ((θ' + (θ + 1)) / 2 / 2)
      (1 / 2)) L.hc hw (by linarith) (by linarith) l' l1 hcw' hcne (by
    rw [X.step _ _ (by norm_num)]
    exact X.mem_sec hw (by linarith) (by linarith) ⟨by linarith, by linarith⟩ (by norm_num))
  have hx0 : x₁ ≠ -x₁ := fun h => hcne (by have h5 : (2 : ℂ) * x₁ = 0 := by linear_combination h
                                           have h6 : x₁ = 0 := by simpa using h5
                                           rw [← a1, h6]; simp [f])
  -- both parities
  have key : ∃ x₂ : ℂ, x₂ ≠ -x₂ ∧ Ld (Rb c) ((θ' + A) / 2) x₂ ∧ Ld (Rb c) ((θ + B) / 2) x₂ := by
    rcases Int.even_or_odd (A - k) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj' : (A : ℝ) = k + (j + j) := by have : A = k + (j + j) := by omega
                                             exact_mod_cast this
      obtain ⟨i, hi⟩ : ∃ i, B - A = 2 * i + 1 := Int.not_even_iff_odd.1 hodd
      have hi' : (B : ℝ) = A + (2 * i + 1) := by have : B = A + (2 * i + 1) := by omega
                                                 exact_mod_cast this
      refine ⟨x₁, hx0, ?_, ?_⟩
      · have := X.ld_add j a2; rwa [show (θ' + k) / 2 + j = (θ' + A) / 2 by linarith] at this
      · have := X.ld_add (j + i) a3; rwa [show (θ + 1 + k) / 2 + ((j + i : ℤ) : ℝ) = (θ + B)
          / 2 by push_cast; linarith] at this
    · have hj' : (A : ℝ) = k + (2 * j + 1) := by have : A = k + (2 * j + 1) := by omega
                                                 exact_mod_cast this
      obtain ⟨i, hi⟩ : ∃ i, B - A = 2 * i + 1 := Int.not_even_iff_odd.1 hodd
      have hi' : (B : ℝ) = A + (2 * i + 1) := by have : B = A + (2 * i + 1) := by omega
                                                 exact_mod_cast this
      refine ⟨-x₁, by rw [neg_neg]; exact hx0.symm, ?_, ?_⟩
      · have := X.ld_add j (X.ld_neg a2); rwa [show (θ' + k) / 2 + 1 / 2 + j = (θ' + A)
          / 2 by linarith] at this
      · have := X.ld_add (j + i) (X.ld_neg a3); rwa [show (θ + 1 + k) / 2 + 1 / 2 + ((j + i : ℤ)
          : ℝ) = (θ + B) / 2 by push_cast; linarith] at this
  obtain ⟨x₂, b0, b1, b2⟩ := key
  obtain ⟨i, hi⟩ : ∃ i, B - A = 2 * i + 1 := Int.not_even_iff_odd.1 hodd
  have hi' : (B : ℝ) = A + (2 * i + 1) := by have : B = A + (2 * i + 1) := by omega
                                             exact_mod_cast this
  have b3 : Ld (Rb c) ((θ' + B) / 2) (-x₂) := by
    have := X.ld_add i (X.ld_neg b1); rwa [show (θ' + A) / 2 + 1 / 2 + i = (θ' + B)
        / 2 by linarith] at this
  have b4 : Ld (Rb c) ((θ + A) / 2) (-x₂) := by
    have := X.ld_add (-i - 1) (X.ld_neg b2); rwa [show (θ + B) / 2 + 1 / 2 + ((-i - 1 : ℤ) : ℝ) =
        (θ + A) / 2 by push_cast; linarith] at this
  -- lift by `f^{P-1}`
  have im : ∀ {x z p}, Ld (Rb c) x p → Ld (Rb c) (2 ^ (P - 1) * x) z → (f c)^[P - 1] p = z :=
      fun {x z p} h h' => tendsto_nhds_unique (X.ld_iter h (P - 1)) h'
  obtain ⟨p, p1, p2⟩ := la θ' l'
  obtain ⟨p₂, p3, p4⟩ := lb θ l
  obtain ⟨q, q1, q2⟩ := la θ l
  obtain ⟨q₂, q3, q4⟩ := lb θ' l'
  have c1 := (land_clos L hθ').1 p2; have c2 := (land_clos L hθ).2 p4
  have c3 := (land_clos L hθ).1 q2; have c4 := (land_clos L hθ').2 q4
  have d1 := im p2 (by rw [eA]; exact b1); have d2 := im p4 (by rw [eB]; exact b2)
  have d3 := im q2 (by rw [eA]; exact b4); have d4 := im q4 (by rw [eB]; exact b3)
  obtain rfl := clos_inj L c1 c2 (d1.trans d2.symm)
  obtain rfl := clos_inj L c3 c4 (d3.trans d4.symm)
  exact ⟨p, q, fun e => b0 (d1.symm.trans ((congrArg _ e).trans d3)), c1, c3, p1, q1, p2, p4, q2,
      q4⟩

/-! ## 3. The rays at the next center -/

/-- a ray at the next center is in one of the two arcs of the strip -/
lemma in_arc (L : Lv c P t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : P < m) {x : ℝ}
    (hx : Ld (Rb c) x v) (hxt : x ∈ Ioo t t') :
    x ∈ Ioo t (t + (t' - t) / 2 ^ P) ∨ x ∈ Ioo (t' - (t' - t) / 2 ^ P) t' :=
  by
  have X := L.dyn
  have hvf : v ∈ fill c := L₂.A.C.mem
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  obtain ⟨α, Q⟩ := L.Q
  have h1 : Rb c x 1 ∈ Sec' (Rb c) P y y' t t' :=
    by
    have :=
      L.ray_strip (Nat.zero_le _) hvf
        (by rw [Sp, Function.iterate_zero, image_id]; exact (L.K_sub L₂ h).2 L₂.I.ymem) hx
        (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
    rwa [Sp, Function.iterate_zero, image_id] at this
  obtain ⟨k, hk⟩ := X.angle_sec' L.A.hJ L.A.C Q one_pos h1
  have h2 : x + k ∈ Ioo t t' := by
    rcases hk with hk | hk <;> exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have h3 : (-1 : ℝ) < k := by linarith [h2.1, hxt.2]
  have h4 : (k : ℝ) < 1 := by linarith [h2.2, hxt.1]
  have h3 : (-1 : ℤ) < k := by exact_mod_cast h3
  have h4 : k < (1 : ℤ) := by exact_mod_cast h4
  obtain rfl : k = 0 := by omega
  simpa using hk

/-- **`h₀ s'` and `h₁ s` land at `v`, and `h₀ s`, `h₁ s'` at the other preimage.** -/
theorem base (L : Lv c P t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : P < m) (hv : (f c)^[P] v =
    v) :
    ∃ p', v ≠ p' ∧ p' ∈ closure (Sec' (Rb c) P y y' t t') ∧ (f c)^[P] p' = v ∧ Ld (Rb c)
        (hh t P s') v ∧ Ld (Rb c) (hh t' P s) v ∧ Ld (Rb c) (hh t P s) p' ∧ Ld (Rb c) (hh t' P s')
        p' := by
  have X := L.dyn
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have D := L.isDeep L₂ h
  have hs := L₂.A.C.lt
  have hvK := (L.deeper L₂ h).2.1
  have hvc := K_clos L hvK
  obtain ⟨p, p', e0, c1, c2, e1, e2, l1, l2, l3, l4⟩ := two L D.mem.1 hs D.mem'.2 L₂.A.C.land
      L₂.A.C.land' L₂.A.C.crit
  rcases third L c1 c2 hvc e0 (e1.trans e2.symm) (hv.trans e1.symm) with rfl | rfl
  · exact ⟨p', e0, c2, e2, l1, l2, l3, l4⟩
  exfalso
  have hvf : v ∈ fill c := L₂.A.C.mem
  have hpf : p ∈ fill c := L.A.land_K l1
  obtain ⟨A, hA⟩ := L.A.C.per
  obtain ⟨B, hB⟩ := L.A.C.per'
  have q : (0 : ℝ) < 2 ^ P := by positivity
  -- the image of a ray at `v`
  have next : ∀ x, Ld (Rb c) x v → ∀ k : ℤ, Ld (Rb c) (2 ^ P * x + k) v := fun x hx k => by
    have := X.ld_iter hx P; rw [hv] at this; exact X.ld_add k this
  have hs1 := D.mem; have hs1' := D.mem'
  have hin := fun x hx hxt => in_arc L L₂ h (x := x) hx hxt
  -- a ray in one of the arcs is the image of a ray at `v`
  have up0 : ∀ x, Ld (Rb c) x v → x ∈ Ioo t (t + (t' - t) / 2 ^ P) → ∃ e ∈ Ioo t t', Ld (Rb c)
      e v ∧ hh t P e = x := fun x hx h1 => by
    refine ⟨t + 2 ^ P * (x - t), ⟨by have := mul_pos q (sub_pos.2 h1.1); linarith, ?_⟩, ?_, ?_⟩
    · have := (lt_div_iff₀' q).1 (show x - t < (t' - t) / 2 ^ P by linarith [h1.2]); linarith
    · have := next x hx (-A); rwa [show 2 ^ P * x + ((-A : ℤ) : ℝ) = t + 2 ^ P * (x - t)
        by push_cast; linarith] at this
    · unfold hh; field_simp; ring
  have up1 : ∀ x, Ld (Rb c) x v → x ∈ Ioo (t' - (t' - t) / 2 ^ P) t' → ∃ e ∈ Ioo t t', Ld (Rb c)
      e v ∧ hh t' P e = x := fun x hx h1 => by
    refine ⟨t' - 2 ^ P * (t' - x), ⟨?_, by have := mul_pos q (sub_pos.2 h1.2); linarith⟩, ?_, ?_⟩
    · have := (lt_div_iff₀' q).1 (show t' - x < (t' - t) / 2 ^ P by linarith [h1.1]); linarith
    · have := next x hx (-B); rwa [show 2 ^ P * x + ((-B : ℤ) : ℝ) = t' - 2 ^ P * (t' - x)
        by push_cast; linarith] at this
    · unfold hh; field_simp; ring
  have none := L₂.A.C.none
  have hb := hh_ioo L hs1; have hb' := hh_ioo L hs1'
  rcases hin s L₂.A.C.land hs1 with h1 | h1
  · obtain ⟨e, he, e1, e2⟩ := up0 s L₂.A.C.land h1
    have h2 : s < e := by have := (hh_ioo L he).2.2.2.1; linarith
    have h3 : s' < e := by
      rcases lt_trichotomy e s' with h3 | rfl | h3
      · exact absurd e1 (none e ⟨h2, h3⟩)
      · exact absurd (Dyn.ld_unique l1 (e2 ▸ L₂.A.C.land)) e0
      · exact h3
    exact cross X L.A.hJ hvf hpf e0.symm (hh_lt P hs) (hh_lt P h3) (by rw [e2]; exact hb.2.2.2.2)
        (by linarith [hb.1.1, hb.2.1.2]) l3 l1 (e2 ▸ L₂.A.C.land) l2
  · rcases hin s' L₂.A.C.land' hs1' with h2 | h2
    · linarith [h1.1, h2.2]
    obtain ⟨e, he, e1, e2⟩ := up1 s' L₂.A.C.land' h2
    have h3 : e < s' := by have := (hh_ioo L he).2.2.2.2; linarith
    have h4 : e < s := by
      rcases lt_trichotomy e s with h4 | rfl | h4
      · exact h4
      · exact absurd (Dyn.ld_unique l2 (e2 ▸ L₂.A.C.land')) e0
      · exact absurd e1 (none e ⟨h4, h3⟩)
    exact cross X L.A.hJ hvf hpf e0.symm (hh_lt P hs) (by rw [e2]; exact hb'.2.2.2.1) (hh_lt P h4)
        (by linarith [hb.1.1, hb.2.1.2]) l3 l1 (e2 ▸ L₂.A.C.land' : Ld (Rb c) (hh t' P e) v) l2

/-! ## 4. The chain -/

/--
the state at the place `j`: the outer pair and the inner pair of rays at `w`, and the critical
value in the outer sector
-/
structure Inv (c y y' : ℂ) (P : ℕ) (t t' s s' : ℝ) (K : Set ℂ) (j : ℕ) (w : ℂ) : Prop where
  mem : w ∈ K
  o₁ : Ld (Rb c) (hh t (P * j) s) w
  o₂ : Ld (Rb c) (hh t' (P * j) s') w
  i₁ : Ld (Rb c) (hh t (P * (j + 1)) s') w
  i₂ : Ld (Rb c) (hh t' (P * (j + 1)) s) w
  crit : c ∈ Sec (Rb c) w (hh t (P * j) s) (hh t' (P * j) s')

/-- all the angles are in the open interval -/
lemma hh_all (L : Lv c P t t' y y' K) (j : ℕ) {x : ℝ} (hx : x ∈ Ioo t t') :
    hh t (P * j) x ∈ Ioo t t' ∧
      hh t' (P * j) x ∈ Ioo t t' ∧ hh t (P * j) x ≤ x ∧ x ≤ hh t' (P * j) x :=
  by
  induction j with
  | zero => simp only [mul_zero, hh_zero]; exact ⟨hx, hx, le_rfl, le_rfl⟩
  | succ j ih =>
    have e : P * (j + 1) = P + P * j := by ring
    rw [e, ← hh_hh, ← hh_hh]
    have h1 := hh_ioo L ih.1; have h2 := hh_ioo L ih.2.1
    exact ⟨h1.1, h2.2.1, h1.2.2.2.1.le.trans ih.2.2.1, ih.2.2.2.trans h2.2.2.2.2.le⟩

lemma K_back (L : Lv c P t t' y y' K) {w : ℂ} (h1 : w ∈ closure (Sec' (Rb c) P y y' t t'))
    (h2 : (f c)^[P] w ∈ K) : w ∈ K :=
  by
  rw [L.kf] at h2 ⊢
  refine ⟨Gr.fill_iter P h2.1, fun k => ?_⟩
  rcases k with _ | k
  · exact h1
  · exact h2.2 k

/-- **One step of the chain.** -/
theorem step (L : Lv c P t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : P < m) (hv : (f c)^[P] v =
    v) (j : ℕ) {w : ℂ} (I : Inv c y y' P t t' s s' K j w) : ∃ w', (f c)^[P] w' = w ∧ Inv c y y' P
    t t' s s' K (j + 1) w' := by
  have X := L.dyn
  have hJ := L.A.hJ
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have D := L.isDeep L₂ h
  have hs := L₂.A.C.lt
  obtain ⟨-, -, -, -, b1, b2, -, -⟩ := base L L₂ h hv
  have hs1 := D.mem; have hs1' := D.mem'
  -- the first inner pair is around the first outer pair
  have g1 : hh t P s' ≤ s := by
    by_contra! h1; exact L₂.A.C.none _ ⟨h1, (hh_ioo L hs1').2.2.2.1⟩ b1
  have g2 : s' ≤ hh t' P s := by
    by_contra! h1; exact L₂.A.C.none _ ⟨(hh_ioo L hs1).2.2.2.2, h1⟩ b2
  have e : P * (j + 1) = P * j + P := by ring
  have e' : P * (j + 1) = P + P * j := by ring
  have e'' : P * (j + 1 + 1) = P + P * (j + 1) := by ring
  set a' := hh t (P * j) s with ha'
  set b' := hh t' (P * j) s' with hb'
  set a := hh t (P * (j + 1)) s' with ha
  set b := hh t' (P * (j + 1)) s with hb
  have h1 : a ≤ a' := by rw [ha, ha', e, ← hh_hh]; exact hh_le _ g1
  have h2 : b' ≤ b := by rw [hb, hb', e, ← hh_hh]; exact hh_le _ g2
  obtain ⟨a1, -, a2, -⟩ := hh_all L j hs1
  obtain ⟨-, a3, -, a4⟩ := hh_all L j hs1'
  obtain ⟨a5, -, -, -⟩ := hh_all L (j + 1) hs1'
  obtain ⟨-, a6, -, -⟩ := hh_all L (j + 1) hs1
  have h3 : a' < b' := by linarith
  have hwf : w ∈ fill c := L.I.sub I.mem
  have crit2 : c ∈ Sec (Rb c) w a b := sec_grow X hJ hwf hwf h1 h3 h2 (by linarith [a5.1, a6.2])
      I.o₁ I.o₂ I.i₁ I.i₂ I.crit
  obtain ⟨p, p', e0, c1, c2, e1, e2, l1, l2, l3, l4⟩ := two (θ := a') (θ' := b') L a1.1 h3 a3.2
      I.o₁ I.o₂ I.crit
  obtain ⟨q, q', d0, k1, k2, d1, d2, m1, m2, m3, m4⟩ := two (θ := a) (θ' := b) L a5.1 (by
      linarith) a6.2 I.i₁ I.i₂ crit2
  have hpf : p ∈ fill c := L.A.land_K l1
  have hpf' : p' ∈ fill c := L.A.land_K l3
  have hq : q' = p' := by
    rcases third L c1 c2 k2 e0 (e1.trans e2.symm) (d2.trans e1.symm) with r1 | r1
    · have r2 : q = p' := (third L c1 c2 k1 e0 (e1.trans e2.symm) (d1.trans e1.symm)).resolve_left
        fun r => d0 (r.trans r1.symm)
      rw [r1] at m3; rw [r2] at m1
      exfalso
      rcases h1.eq_or_lt with r | r
      · rw [r] at m3; exact e0 (Dyn.ld_unique m3 l3)
      rcases h2.eq_or_lt with r' | r'
      · rw [← r'] at m1; exact e0 (Dyn.ld_unique l1 m1)
      exact cross X hJ hpf hpf' e0 (hh_lt P r) (hh_lt P h3) (hh_lt P r') (by linarith [(hh_ioo L
          a5).1.1, (hh_ioo L a6).1.2]) m3 l3 l1 m1
    · exact r1
  rw [hq] at m3 m4
  have u1 : hh t P a' = hh t (P * (j + 1)) s := by rw [ha', hh_hh, e']
  have u2 : hh t' P b' = hh t' (P * (j + 1)) s' := by rw [hb', hh_hh, e']
  have u3 : hh t P a = hh t (P * (j + 1 + 1)) s' := by rw [ha, hh_hh, e'']
  have u4 : hh t' P b = hh t' (P * (j + 1 + 1)) s := by rw [hb, hh_hh, e'']
  have v1 := hh_ioo L a1; have v2 := hh_ioo L a3
  refine ⟨p', e2, K_back L c2 (by rw [e2]; exact I.mem), u1 ▸ l3, u2 ▸ l4, u3 ▸ m3, u4 ▸ m4, ?_⟩
  rw [← u1, ← u2]
  exact sec_grow X hJ hwf hpf' v1.2.2.2.1.le h3 v2.2.2.2.2.le (by linarith [v1.1.1, v2.2.1.2])
      I.o₁ I.o₂ l3 l4 I.crit

section levels
variable (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ)

/-- the rays at `x j`: inner pair of the place `j`, outer pair of the place `j-1` -/
structure Chn (x : ℕ → ℂ) : Prop where
  zero : x 0 = y (N + 1)
  step : ∀ j, (f c)^[n N] (x (j + 1)) = x j
  mem : ∀ j, x j ∈ K N
  inj : Function.Injective x
  inn :
    ∀ j,
      Ld (Rb c) (hh (t N) (n N * (j + 1)) (t' (N + 1))) (x j) ∧
        Ld (Rb c) (hh (t' N) (n N * (j + 1)) (t (N + 1))) (x j)
  out :
    ∀ j,
      Ld (Rb c) (hh (t N) (n N * (j + 1)) (t (N + 1))) (x (j + 1)) ∧
        Ld (Rb c) (hh (t' N) (n N * (j + 1)) (t' (N + 1))) (x (j + 1))

/-- C1 -/
def Marks : Prop := Nst c (N + 2) n t t' y y' K → 1 ≤ N → ∃ x, Chn c N n t t' y K x

/-- **The chain of the preimages of the center.** -/
theorem marks : Marks c N n t t' y y' K := fun S hN =>
  by
  have L := S.lv N hN (by omega)
  have L₂ := S.lv (N + 1) (by omega) (by omega)
  have h := S.mono (i := N) (j := N + 1) (by omega) (by omega)
  have hv := S.fix (k := N) (by omega)
  obtain ⟨p', b0, -, -, b3, b4, b5, -⟩ := base L L₂ h hv
  have I0 :
    Inv c (y N) (y' N) (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) (K N) 0 (y (N + 1)) :=
    ⟨(L.deeper L₂ h).2.1, by simpa [hh_zero] using L₂.A.C.land, by
      simpa [hh_zero] using L₂.A.C.land', by simpa using b3, by simpa using b4, by
      simpa [hh_zero] using L₂.A.C.crit⟩
  choose! F F1 F2 using
    fun (j : ℕ) (w : ℂ)
      (I : Inv c (y N) (y' N) (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) (K N) j w) =>
    step L L₂ h hv j I
  let x : ℕ → ℂ := fun j => Nat.rec (y (N + 1)) (fun j w => F j w) j
  have hx :
    ∀ j, Inv c (y N) (y' N) (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) (K N) j (x j) :=
    fun j => by
    induction j with
    | zero => exact I0
    | succ j ih => exact F2 j _ ih
  have hstep : ∀ j, (f c)^[n N] (x (j + 1)) = x j := fun j => F1 j _ (hx j)
  have hit : ∀ i k, (f c)^[n N * i] (x (i + k)) = x k := fun i k => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, show i + 1 + k = i + k + 1 by ring,
        hstep, ih]
  have h10 : x 1 ≠ y (N + 1) := fun e =>
    b0 (by have := (hx 1).o₁; rw [e, mul_one] at this; exact Dyn.ld_unique this b5)
  have hne : ∀ l, x (l + 1) ≠ y (N + 1) := fun l e =>
    h10
      (by
        have := hit l 1; rw [e] at this
        rw [← this, Function.iterate_mul]; exact Function.iterate_fixed hv l)
  have hlt : ∀ j k, j < k → x j ≠ x k := fun j k hjk e =>
    by
    obtain ⟨l, rfl⟩ : ∃ l, k = j + (l + 1) := ⟨k - j - 1, by omega⟩
    have h1 := hit j (l + 1); have h2 := hit j 0
    rw [add_zero, e, h1] at h2
    exact hne l h2
  refine
    ⟨x, rfl, hstep, fun j => (hx j).mem, fun j k e => ?_, fun j => ⟨(hx j).i₁, (hx j).i₂⟩,
      fun j => ⟨(hx (j + 1)).o₁, (hx (j + 1)).o₂⟩⟩
  rcases lt_trichotomy j k with h1 | h1 | h1
  exacts [absurd e (hlt j k h1), h1, absurd e.symm (hlt k j h1)]
end levels

/-! ## 5. The position of the end point -/

/-- the angles `s`, `s'` do not begin with `q - 1` equal digits, except the first and the last
digit -/
lemma gap_low (L : Lv c P t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : P < m) (hv : (f c)^[P]
    v = v) {q : ℕ} (hq : m = P * (q + 1)) : (t' - t) / 2 ^ (P * q) < s' - t ∧ (t' - t)
    / 2 ^ (P * q) < t' - s := by
  have X := L.dyn
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have D := L.isDeep L₂ h
  have hs1 := D.mem; have hs1' := D.mem'
  obtain ⟨p', b0, -, -, b3, b4, b5, b6⟩ := base L L₂ h hv
  have hyv : ∀ θ, Ld (Rb c) θ v → Ld (Rb c) θ y → False := fun θ l l' => L.orb_ne L₂ h 0 0
      (Dyn.ld_unique l l')
  have r : (0 : ℝ) < 2 ^ (P * q) := by positivity
  have r1 : (1 : ℝ) ≤ 2 ^ (P * q) := one_le_pow₀ one_le_two
  have r2 : (0 : ℝ) < 2 ^ P := by positivity
  have hvq : (f c)^[P * q] v = v := by rw [Function.iterate_mul]; exact Function.iterate_fixed hv q
  obtain ⟨A, hA⟩ := LitRen.fix_mul L.A.C.per q
  obtain ⟨B, hB⟩ := LitRen.fix_mul L.A.C.per' q
  obtain ⟨A₁, hA₁⟩ := L.A.C.per
  obtain ⟨B₁, hB₁⟩ := L.A.C.per'
  obtain ⟨S, hS⟩ := L₂.A.C.per
  obtain ⟨S', hS'⟩ := L₂.A.C.per'
  have em : (2 : ℝ) ^ m = 2 ^ P * 2 ^ (P * q) := by rw [hq, ← pow_add]; congr 1; ring
  rw [em] at hS hS'
  -- a ray at `v` that is mapped to an angle congruent to `x ∈ {s, s'}`
  have key : ∀ {e x : ℝ} {k : ℤ}, Ld (Rb c) e v → e ∈ Ioo t t' → x ∈ Ioo t t' → 2 ^ P * e =
      x + k → e = hh t P x ∨ e = hh t' P x := fun {e x k} hl he hx hk => by
    have eq : ∀ {z : ℝ} {j : ℤ}, z ∈ Ioo t t' → z = x + j → z = x := fun {z j} hz hj => by
      have h3 : (-1 : ℝ) < j := by linarith [hz.1, hx.2]
      have h4 : (j : ℝ) < 1 := by linarith [hz.2, hx.1]
      have h3 : (-1 : ℤ) < j := by exact_mod_cast h3
      have h4 : j < (1 : ℤ) := by exact_mod_cast h4
      obtain rfl : j = 0 := by omega
      simpa using hj
    rcases in_arc L L₂ h hl he with h1 | h1
    · have h2 := (lt_div_iff₀' r2).1 (show e - t < (t' - t) / 2 ^ P by linarith [h1.2])
      have h3 := mul_pos r2 (sub_pos.2 h1.1)
      have h4 := eq (z := t + 2 ^ P * (e - t)) (j := k - A₁) ⟨by linarith, by linarith⟩
          (by push_cast; linarith)
      left; unfold hh; rw [← h4]; field_simp; ring
    · have h2 := (lt_div_iff₀' r2).1 (show t' - e < (t' - t) / 2 ^ P by linarith [h1.1])
      have h3 := mul_pos r2 (sub_pos.2 h1.2)
      have h4 := eq (z := t' - 2 ^ P * (t' - e)) (j := k - B₁) ⟨by linarith, by linarith⟩
          (by push_cast; linarith)
      right; unfold hh; rw [← h4]; field_simp; ring
  constructor
  · by_contra! hcon
    set e := t + 2 ^ (P * q) * (s' - t) with he
    have e1 : s' ≤ e := by rw [he]; nlinarith [hs1'.1]
    have e2 : e ≤ t' := by have := (le_div_iff₀' r).1 hcon; linarith
    have l : Ld (Rb c) e v := by
      have := X.ld_add (-A) (X.ld_iter L₂.A.C.land' (P * q)); rw [hvq] at this
      rwa [show 2 ^ (P * q) * s' + ((-A : ℤ) : ℝ) = e by rw [he]; push_cast; linarith] at this
    have e3 : e < t' := e2.lt_of_ne fun h1 => hyv _ l (h1 ▸ L.A.C.land')
    rcases key (e := e) (x := s') (k := S' - 2 ^ P * A) l ⟨hs1'.1.trans_le e1, e3⟩
        hs1' (by rw [he]; push_cast; linear_combination hS' - 2 ^ P * hA) with h1 | h1
    · linarith [(hh_ioo L hs1').2.2.2.1]
    · exact b0 (Dyn.ld_unique l (h1 ▸ b6))
  · by_contra! hcon
    set e := t' - 2 ^ (P * q) * (t' - s) with he
    have e1 : e ≤ s := by rw [he]; nlinarith [hs1.2]
    have e2 : t ≤ e := by have := (le_div_iff₀' r).1 hcon; linarith
    have l : Ld (Rb c) e v := by
      have := X.ld_add (-B) (X.ld_iter L₂.A.C.land (P * q)); rw [hvq] at this
      rwa [show 2 ^ (P * q) * s + ((-B : ℤ) : ℝ) = e by rw [he]; push_cast; linarith] at this
    have e3 : t < e := e2.lt_of_ne fun h1 => hyv _ l (h1 ▸ L.A.C.land)
    rcases key (e := e) (x := s) (k := S - 2 ^ P * B) l ⟨e3, e1.trans_lt hs1.2⟩
        hs1 (by rw [he]; push_cast; linear_combination hS - 2 ^ P * hB) with h1 | h1
    · exact b0 (Dyn.ld_unique l (h1 ▸ b5))
    · linarith [(hh_ioo L hs1).2.2.2.2]

section levels
variable (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ)

/--
E1: all words of digits that begin with `l` equal digits are behind the place `g`, if `l ≥ g + q`
-/
def Pos : Prop :=
  Nst c (N + 2) n t t' y y' K →
    1 ≤ N →
      ∀ g l,
        g + n (N + 1) / n N ≤ l →
          ∀ ρ ∈ Icc (t N) (t' N),
            hh (t N) (n N * l) ρ < hh (t N) (n N * (g + 1)) (t' (N + 1)) ∧
              hh (t' N) (n N * (g + 1)) (t (N + 1)) < hh (t' N) (n N * l) ρ

theorem pos : Pos c N n t t' y y' K := fun S hN g l hgl ρ hρ => by
  have L := S.lv N hN (by omega)
  have L₂ := S.lv (N + 1) (by omega) (by omega)
  have h := S.mono (i := N) (j := N + 1) (by omega) (by omega)
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  obtain ⟨q, hq⟩ := S.dvd N (by omega)
  have hP := L.hn
  rw [hq, Nat.mul_div_cancel_left _ hP] at hgl
  obtain ⟨q, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by have : q ≠ 0 :=
      fun h0 => (by rw [h0, mul_zero] at hq; have := L₂.hn; omega); omega⟩
  obtain ⟨g1, g2⟩ := gap_low L L₂ h (S.fix (by omega)) hq
  have r : (0 : ℝ) < 2 ^ (n N * (g + 1)) := by positivity
  have e1 : (2 : ℝ) ^ (n N * q) * 2 ^ (n N * (g + 1)) ≤ 2 ^ (n N * l) := by
    rw [← pow_add, ← mul_add]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega))
  have key : ∀ {a b : ℝ}, a ≤ t' N - t N → (t' N - t N) / 2 ^ (n N * q) < b → a / 2 ^ (n N * l)
      < b / 2 ^ (n N * (g + 1)) := fun {a b} ha hb => by
    calc a / 2 ^ (n N * l) ≤ (t' N - t N) / 2 ^ (n N * l) := by gcongr
      _ ≤ (t' N - t N) / (2 ^ (n N * q) * 2 ^ (n N * (g + 1))) := div_le_div_of_nonneg_left (by
          linarith) (by positivity) e1
      _ = (t' N - t N) / 2 ^ (n N * q) / 2 ^ (n N * (g + 1)) := by rw [div_div]
      _ < _ := by gcongr
  have k1 := key (show ρ - t N ≤ t' N - t N by linarith [hρ.2]) g1
  have k2 := key (show t' N - ρ ≤ t' N - t N by linarith [hρ.1]) g2
  unfold hh
  rw [show (t (N + 1) - t' N) / 2 ^ (n N * (g + 1)) = -((t' N - t (N + 1)) / 2 ^ (n N * (g + 1)))
      by ring, show (ρ - t' N) / 2 ^ (n N * l) = -((t' N - ρ) / 2 ^ (n N * l)) by ring]
  constructor <;> linarith
end levels

end MLC.Wv
