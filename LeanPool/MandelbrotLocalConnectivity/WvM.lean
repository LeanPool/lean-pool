/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvL
public import LeanPool.MandelbrotLocalConnectivity.WvC

/-!
# The bands between the places of the chain

Two levels: `(P, t, t', y, K)` and the next one `(m, s, s', v, K₂)`, and the chain `x 0 = v`, `f^P
(x (j+1)) = x j` of `Wv.marks` (`Cx`). `G j` is the sector at `x j` that is before the place `j`;
`Bn j` the closed band
between the outer rays at `x (j+1)` and the inner rays at `x j`.

* `Bn_sub`: the bands are in the strip; `G_mono`, `cl_G`: the sectors increase;
* **`Bn_maps`, `Bn_surj`, `Bn_inj`: `f^P` maps the band `j + 1` bijectively onto the band `j`;**
  `Bn_zero`, `Bn_zero_of`: the band 0 is the preimage in the strip of the closed sector at `v`.

*Proof.* With `Rs.has` everything is a statement on angles. `not_two`: two points of the strip
with `f^{P-1} z' = - f^{P-1} z` are not on the same side of the band 0.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- two levels and the chain -/
structure Cx (c y y' v v' : ℂ) (P m : ℕ) (t t' s s' : ℝ) (K K₂ : Set ℂ) (x : ℕ → ℂ) :
    Prop where
  L : Lv c P t t' y y' K
  L₂ : Lv c m s s' v v' K₂
  h : P < m
  hv : (f c)^[P] v = v
  zero : x 0 = v
  step : ∀ j, (f c)^[P] (x (j + 1)) = x j
  mem : ∀ j, x j ∈ K
  inj : Function.Injective x
  inn :
    ∀ j, Ld (Rb c) (hh t (P * (j + 1)) s') (x j) ∧ Ld (Rb c) (hh t' (P * (j + 1)) s) (x j)
  out :
    ∀ j,
      Ld (Rb c) (hh t (P * (j + 1)) s) (x (j + 1)) ∧
        Ld (Rb c) (hh t' (P * (j + 1)) s') (x (j + 1))

/-- before the place `j` -/
def G (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (j : ℕ) : Set ℂ :=
  Sec (Rb c) (x j) (hh t (P * (j + 1)) s') (hh t' (P * (j + 1)) s)
/-- before the outer rays of the place `j` -/
def Og (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (j : ℕ) : Set ℂ :=
  Sec (Rb c) (x (j + 1)) (hh t (P * (j + 1)) s) (hh t' (P * (j + 1)) s')
/-- the closed band of the place `j` -/
def Bn (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (j : ℕ) : Set ℂ :=
  closure (Og c P t t' s s' x j) \ G c P t t' s s' x j
/-- the rays that bound the band -/
def RJ (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (j : ℕ) : Set ℂ :=
  (ry (Rb c) (x j) (hh t (P * (j + 1)) s') ∪ ry (Rb c) (x j) (hh t' (P * (j + 1)) s)) ∪
    (ry (Rb c) (x (j + 1)) (hh t (P * (j + 1)) s) ∪
      ry (Rb c) (x (j + 1)) (hh t' (P * (j + 1)) s'))
/-- the rays that bound the strip -/
def R4 (c : ℂ) (P : ℕ) (t t' : ℝ) (y y' : ℂ) : Set ℂ :=
  ry (Rb c) y t ∪ ry (Rb c) y t' ∪
    (ry (Rb c) y' (t + (t' - t) / 2 ^ P) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ P))

lemma hh_succ (a : ℝ) (P j : ℕ) (u : ℝ) :
    hh a (P * (j + 1 + 1)) u = hh a P (hh a (P * (j + 1)) u) := by rw [hh_hh]; congr 1; ring

/-- the parity of the digits: `f^{P-1}` maps the two ends of the strip to opposite sides -/
lemma parity {c y y' : ℂ} {P : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c P t t' y y' K) {A B : ℤ}
    (hA : 2 ^ P * t = t + A) (hB : 2 ^ P * t' = t' + B) : ∃ k : ℤ, B - A = 2 * k + 1 :=
  by
  have X := L.dyn
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
  have hP : (2 : ℝ) ^ P = 2 ^ (P - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel L.hn]
  have hθ : (t + t') / 2 ∈ Ioo t t' := ⟨by linarith, by linarith⟩
  set θ := (t + t') / 2
  have eA : 2 ^ (P - 1) * hh t P θ = (θ + A) / 2 :=
    by unfold hh; rw [hP] at hA ⊢; field_simp; linarith
  have eB : 2 ^ (P - 1) * hh t' P θ = (θ + B) / 2 := by
    unfold hh; rw [hP] at hB ⊢
    field_simp; linarith
  refine Int.not_even_iff_odd.1 fun ⟨k, hk⟩ => ?_
  obtain ⟨i1, i2⟩ := hh_in L hθ
  have i3 := (hh_ioo L hθ).2.2.1
  have hk' : (B : ℝ) - A = k + k := by exact_mod_cast hk
  have e : (f c)^[P - 1] (Rb c (hh t P θ) 1) = (f c)^[P - 1] (Rb c (hh t' P θ) 1) := by
    rw [X.step_iter _ _ _ one_pos, X.step_iter _ _ _ one_pos, eA, eB,
      show (θ + B) / 2 = (θ + A) / 2 + k by linarith, X.add _ _ (by positivity)]
  have e2 :=
    clos_inj L (subset_closure (L.A.mem_sec' i1 one_pos))
      (subset_closure (Pb.up L.A i2 one_pos)) e
  obtain ⟨-, j, hj⟩ := (X.inj _ _ _ _ one_pos one_pos).1 e2
  have h6 : (0 : ℝ) < j := by linarith
  have h7 : (j : ℝ) < 1 := by linarith [i1.1, i2.2]
  have h6 : 0 < j := by exact_mod_cast h6
  have h7 : j < 1 := by exact_mod_cast h7
  omega

/-- the closure of a sector is in the next one -/
lemma cl_grow {c p q : ℂ} (hc : c ∈ M) (hp : p ∈ fill c) (hq : q ∈ fill c) (hpq : p ≠ q)
    {a b a' b' : ℝ} (h1 : a' < a) (h2 : a < b) (h3 : b < b') (h4 : b' < a' + 1)
    (l1 : Ld (Rb c) a p) (l2 : Ld (Rb c) b p) (l3 : Ld (Rb c) a' q) (l4 : Ld (Rb c) b' q) :
    closure (Sec (Rb c) p a b) ⊆ Sec (Rb c) q a' b' := fun z hz =>
  by
  have X := dynM hc
  by_cases h : z ∈ Sec (Rb c) p a b
  · exact sec_grow X Tn.hyps.jan hp hq h1.le h2 h3.le h4 l1 l2 l3 l4 h
  have ho : IsOpen (Sec (Rb c) p a b) :=
    ((X.ry_closed l1).union (X.ry_closed l2)).isOpen_compl.connectedComponentIn
  rcases sec_front ho ⟨hz, fun h'' => h (interior_subset h'')⟩ with h' | h'
  · exact
      (ry_sec hc hq hp hpq (by linarith) h4 l3 l4 l1 h').2
        ⟨0, by simpa using ⟨h1, by linarith⟩⟩
  · exact
      (ry_sec hc hq hp hpq (by linarith) h4 l3 l4 l2 h').2
        ⟨0, by simpa using ⟨by linarith, h3⟩⟩

namespace Cx
variable {c y y' v v' : ℂ} {P m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}
  (H : Cx c y y' v v' P m t t' s s' K K₂ x)
include H

local notation "S'" => Sec' (Rb c) P y y' t t'
local notation "GG" => G c P t t' s s' x
local notation "OO" => Og c P t t' s s' x
local notation "BB" => Bn c P t t' s s' x
local notation "RR" => RJ c P t t' s s' x
local notation "R₄" => R4 c P t t' y y'
local notation "a₀" => hh t P
local notation "b₀" => hh t' P

lemma hc : c ∈ M := H.L.hc
lemma dy : Dyn (Rb c) (fill c) (f c) (Gr c) := H.L.dyn
lemma yf : y ∈ fill c := H.L.A.C.mem
lemma y'f : y' ∈ fill c := H.L.A.land_K H.L.A.l₃
lemma vf : v ∈ fill c := H.L₂.A.C.mem
lemma xf (j : ℕ) : x j ∈ fill c := by have := H.mem j; rw [H.L.kf] at this; exact this.1

lemma hs : s ∈ Ioo t t' := (H.L.isDeep H.L₂ H.h).mem
lemma hs' : s' ∈ Ioo t t' := (H.L.isDeep H.L₂ H.h).mem'
lemma ss : s < s' := H.L₂.A.C.lt

/-- the angles near the ends of the strip -/
lemma lr (j : ℕ) {u : ℝ} (hu : u ∈ Ioo t t') :
    hh t (P * (j + 1)) u ∈ Ioo t (t + (t' - t) / 2 ^ P) ∧
      hh t' (P * (j + 1)) u ∈ Ioo (t' - (t' - t) / 2 ^ P) t' :=
  by
  have h1 := hh_all H.L j hu
  have e : P * (j + 1) = P + P * j := by ring
  rw [e, ← hh_hh, ← hh_hh]
  exact ⟨(hh_in H.L h1.1).1, (hh_in H.L h1.2.1).2⟩

lemma l_io (j : ℕ) {u : ℝ} (hu : u ∈ Ioo t t') :
    hh t (P * (j + 1)) u ∈ Ioo t t' ∧ hh t' (P * (j + 1)) u ∈ Ioo t t' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  obtain ⟨h1, h2⟩ := H.lr j hu
  exact ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨by linarith [h2.1], h2.2⟩⟩

lemma ks : a₀ s' ≤ s ∧ s' ≤ b₀ s :=
  by
  obtain ⟨p', -, -, -, l1, l2, -, -⟩ := base H.L H.L₂ H.h H.hv
  have h1 := hh_ioo H.L H.hs; have h2 := hh_ioo H.L H.hs'
  exact
    ⟨le_of_not_gt fun h => H.L₂.A.C.none _ ⟨h, h2.2.2.2.1⟩ l1,
      le_of_not_gt fun h => H.L₂.A.C.none _ ⟨h1.2.2.2.2, h⟩ l2⟩

/-- the order of the angles at one place -/
lemma ord (j : ℕ) :
    hh t (P * (j + 1)) s < hh t (P * (j + 1)) s' ∧
      hh t (P * (j + 1)) s' < hh t' (P * (j + 1)) s ∧
        hh t' (P * (j + 1)) s < hh t' (P * (j + 1)) s' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  exact ⟨hh_lt _ H.ss, by linarith [(H.lr j H.hs').1.2, (H.lr j H.hs).2.1], hh_lt _ H.ss⟩

/-- the order of the angles at two places -/
lemma ord' (j : ℕ) :
    hh t (P * (j + 1 + 1)) s' ≤ hh t (P * (j + 1)) s ∧
      hh t' (P * (j + 1)) s' ≤ hh t' (P * (j + 1 + 1)) s :=
  by
  have e : ∀ a u, hh a (P * (j + 1 + 1)) u = hh a (P * (j + 1)) (hh a P u) := fun a u => by
    rw [hh_hh]; congr 1
  rw [e, e]; exact ⟨hh_le _ H.ks.1, hh_le _ H.ks.2⟩

/-- the angles of the chain compared with `s`, `s'` -/
lemma ord₀ (j : ℕ) : hh t (P * (j + 1)) s' ≤ s ∧ s' ≤ hh t' (P * (j + 1)) s := by
  induction j with
  | zero => simpa using H.ks
  | succ j ih =>
    exact
      ⟨(H.ord' j).1.trans ((H.ord j).1.le.trans ih.1),
        ih.2.trans ((H.ord j).2.2.le.trans (H.ord' j).2)⟩

/-- a sector with both angles in `(t, t')`: no integers -/
lemma sec_iff {E : Set ℂ} {z p : ℂ} {θ a b : ℝ} (h : Has c E z θ) (hθ : θ ∈ Icc t t')
    (hp : p ∈ fill c) (ha : a ∈ Ioo t t') (hb : b ∈ Ioo t t') (hab : a < b)
    (l : Ld (Rb c) a p) (l' : Ld (Rb c) b p) (hE : ry (Rb c) p a ∪ ry (Rb c) p b ⊆ E) :
    z ∈ Sec (Rb c) p a b ↔ θ ∈ Ioo a b :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  rw [h.sec H.hc hp hab (by linarith [ha.1, hb.2]) l l' hE]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
  have h1 : (-1 : ℝ) < k := by linarith [hk.1, hθ.2, ha.1]
  have h2 : (k : ℝ) < 1 := by linarith [hk.2, hθ.1, hb.2]
  have h1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2 : k < (1 : ℤ) := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simpa using hk

lemma rs4 : Rs c R₄ :=
  ((Rs.ray H.hc H.yf H.L.A.C.land).union (Rs.ray H.hc H.yf H.L.A.C.land')).union
    ((Rs.ray H.hc H.y'f H.L.A.l₃).union (Rs.ray H.hc H.y'f H.L.A.l₄))
lemma rsJ (j : ℕ) : Rs c (RR j) :=
  ((Rs.ray H.hc (H.xf _) (H.inn j).1).union (Rs.ray H.hc (H.xf _) (H.inn j).2)).union
    ((Rs.ray H.hc (H.xf _) (H.out j).1).union (Rs.ray H.hc (H.xf _) (H.out j).2))
lemma rsv : Rs c (ry (Rb c) v s ∪ ry (Rb c) v s') :=
  (Rs.ray H.hc H.vf H.L₂.A.C.land).union (Rs.ray H.hc H.vf H.L₂.A.C.land')

lemma op_S : IsOpen S' := H.rs4.closed.isOpen_compl.connectedComponentIn
lemma op_G (j : ℕ) : IsOpen (GG j) :=
  ((H.dy.ry_closed (H.inn j).1).union
      (H.dy.ry_closed (H.inn j).2)).isOpen_compl.connectedComponentIn
lemma op_O (j : ℕ) : IsOpen (OO j) :=
  ((H.dy.ry_closed (H.out j).1).union
      (H.dy.ry_closed (H.out j).2)).isOpen_compl.connectedComponentIn
lemma cl_B (j : ℕ) : IsClosed (BB j) := isClosed_closure.sdiff (H.op_G j)

/-- **the angle of a point of the strip** -/
lemma rep {E : Set ℂ} {z : ℂ} {θ : ℝ} (h : Has c E z θ) (hE : R₄ ⊆ E) (hz : z ∈ S') :
    ∃ u ∈ Ioo t t', Has c E z (a₀ u) ∨ Has c E z (b₀ u) :=
  by
  obtain ⟨α, Q⟩ := H.L.Q
  have h1 : Rb c θ 1 ∈ S' :=
    comp_sub H.L.A.mid_mem isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hE))
      (mem_connectedComponentIn (F := Eᶜ) h.1) hz (h.2 1 one_pos)
  have q : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨k, hk | hk⟩ := H.dy.angle_sec' Tn.hyps.jan H.L.A.C Q one_pos h1
  · refine
      ⟨t + 2 ^ P * (θ + k - t), ⟨by have := mul_pos q (sub_pos.2 hk.1); linarith, ?_⟩,
        Or.inl ?_⟩
    · have := (lt_div_iff₀' q).1 (show θ + k - t < (t' - t) / 2 ^ P by linarith [hk.2]);
      linarith
    · have := h.add H.hc k;
      rwa [show θ + k = a₀ (t + 2 ^ P * (θ + k - t)) by unfold hh; field_simp; ring] at this
  · refine
      ⟨t' - 2 ^ P * (t' - (θ + k)), ⟨?_, by have := mul_pos q (sub_pos.2 hk.2); linarith⟩,
        Or.inr ?_⟩
    · have := (lt_div_iff₀' q).1 (show t' - (θ + k) < (t' - t) / 2 ^ P by linarith [hk.1]);
      linarith
    · have := h.add H.hc k;
      rwa [show θ + k = b₀ (t' - 2 ^ P * (t' - (θ + k))) by unfold hh; field_simp; ring] at
        this

lemma of_rep {E : Set ℂ} {z : ℂ} {θ : ℝ} (h : Has c E z θ) (hE : R₄ ⊆ E)
    (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t') : z ∈ S' :=
  by
  have h1 : Rb c θ 1 ∈ S' :=
    hθ.elim (fun h => H.L.A.mem_sec' h one_pos) fun h => Pb.up H.L.A h one_pos
  exact
    comp_sub H.L.A.mid_mem isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hE)) (h.2 1 one_pos) h1
      (mem_connectedComponentIn (F := Eᶜ) h.1)

/-- `f^P` on the angles -/
lemma stepA {E : Set ℂ} {z : ℂ} {u : ℝ}
    (h : Has c ((f c)^[P] ⁻¹' E) z (a₀ u) ∨ Has c ((f c)^[P] ⁻¹' E) z (b₀ u)) :
    Has c E ((f c)^[P] z) u := by
  obtain ⟨A, hA⟩ := H.L.A.C.per
  obtain ⟨B, hB⟩ := H.L.A.C.per'
  rcases h with h | h
  · have := (h.iter H.hc).add H.hc (-A);
    rwa [show 2 ^ P * a₀ u + ((-A : ℤ) : ℝ) = u by unfold hh; push_cast; field_simp; linarith] at
      this
  · have := (h.iter H.hc).add H.hc (-B);
    rwa [show 2 ^ P * b₀ u + ((-B : ℤ) : ℝ) = u by unfold hh; push_cast; field_simp; linarith] at
      this

/-! ### The points of the chain -/

lemma pw_x (j : ℕ) : (f c)^[P * j] (x j) = v := by
  induction j with
  | zero => simpa using H.zero
  | succ j ih => rw [show P * (j + 1) = P * j + P by ring, Function.iterate_add_apply, H.step, ih]

lemma x_ne (j : ℕ) : x j ≠ y := fun h => by
  have h1 := H.pw_x j; rw [h, H.L.fix_mul] at h1
  have h2 := (H.L.deeper H.L₂ H.h).1; rw [← h1] at h2
  exact Lv.y_not h2

lemma x_ne' (j : ℕ) : x j ≠ y' := fun h => by
  have h1 : (f c)^[P] (x j) = y := by rw [h]; exact H.L.map'
  rcases j with _ | j
  · rw [H.zero, H.hv, ← H.zero] at h1; exact H.x_ne 0 h1
  · rw [H.step] at h1; exact H.x_ne j h1

lemma x_S (j : ℕ) : x j ∈ S' :=
  TnI.sec'_of H.L.A (K_clos H.L (H.mem j)) (H.xf j) (H.x_ne j) (H.x_ne' j)

/-! ### The bands -/

/-- a point of a ray of the chain is in the strip -/
lemma RJ_S (j : ℕ) : RR j ⊆ S' := by
  have k1 := H.lr j H.hs; have k2 := H.lr j H.hs'
  have key :
    ∀ i θ,
      θ ∈ Ioo t (t + (t' - t) / 2 ^ P) ∪ Ioo (t' - (t' - t) / 2 ^ P) t' →
        ry (Rb c) (x i) θ ⊆ S' :=
    by
    rintro i θ hθ _ (rfl | ⟨u, hu, rfl⟩)
    · exact H.x_S i
    · exact hθ.elim (fun h => H.L.A.mem_sec' h hu) fun h => Pb.up H.L.A h hu
  exact
    union_subset (union_subset (key _ _ (Or.inl k2.1)) (key _ _ (Or.inr k1.2)))
      (union_subset (key _ _ (Or.inl k1.1)) (key _ _ (Or.inr k2.2)))

lemma G_iff {E : Set ℂ} {z : ℂ} {θ : ℝ} (j : ℕ) (h : Has c E z θ) (hθ : θ ∈ Icc t t')
    (hE : RR j ⊆ E) : z ∈ GG j ↔ θ ∈ Ioo (hh t (P * (j + 1)) s') (hh t' (P * (j + 1)) s) :=
  H.sec_iff h hθ (H.xf j) (H.l_io j H.hs').1 (H.l_io j H.hs).2 (H.ord j).2.1 (H.inn j).1
    (H.inn j).2 (subset_union_left.trans hE)

lemma O_iff {E : Set ℂ} {z : ℂ} {θ : ℝ} (j : ℕ) (h : Has c E z θ) (hθ : θ ∈ Icc t t')
    (hE : RR j ⊆ E) : z ∈ OO j ↔ θ ∈ Ioo (hh t (P * (j + 1)) s) (hh t' (P * (j + 1)) s') :=
  H.sec_iff h hθ (H.xf _) (H.l_io j H.hs).1 (H.l_io j H.hs').2
    ((H.ord j).1.trans ((H.ord j).2.1.trans (H.ord j).2.2)) (H.out j).1 (H.out j).2
    (subset_union_right.trans hE)

/-- a point of the closed band that is not on the rays is in the outer sector -/
lemma B_off {z : ℂ} {j : ℕ} (hz : z ∈ BB j) (h : z ∉ RR j) : z ∈ OO j := by
  by_contra h'
  exact h (Or.inr (sec_front (H.op_O j) ⟨hz.1, fun h'' => h' (interior_subset h'')⟩))

/-- **the bands are in the strip** -/
theorem B_sub (j : ℕ) : BB j ⊆ S' := fun z hz =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  by_cases h : z ∈ RR j
  · exact H.RJ_S j h
  have hO := H.B_off hz h
  have o := H.ord j
  have i1 := H.lr j H.hs; have i2 := H.lr j H.hs'
  have hE :
    ∀ {q : ℂ} {θ : ℝ},
      q ∈ fill c → (∀ i, x i ≠ q) → Ld (Rb c) θ q → z ∈ ry (Rb c) q θ → Has c (RR j) z θ :=
    fun {q θ} hq hne l hzq => by
    have X := H.dy
    exact
      Has.of_conn (X.ry_conn l) hzq
        (((X.ry_disj hq (H.xf _) l (H.inn j).1 (hne _).symm).union_right
              (X.ry_disj hq (H.xf _) l (H.inn j).2 (hne _).symm)).union_right
          ((X.ry_disj hq (H.xf _) l (H.out j).1 (hne _).symm).union_right
            (X.ry_disj hq (H.xf _) l (H.out j).2 (hne _).symm)))
        fun v hv => Or.inr ⟨v, hv, rfl⟩
  by_cases h4 : z ∈ R₄
  · exfalso
    rcases h4 with (h4 | h4) | (h4 | h4)
    · exact
        lt_irrefl _
          ((H.l_io j H.hs).1.1.trans
            ((H.O_iff j (hE H.yf H.x_ne H.L.A.C.land h4) ⟨le_rfl, n2.le⟩ Subset.rfl).1
                hO).1)
    · exact
        lt_irrefl _
          (((H.O_iff j (hE H.yf H.x_ne H.L.A.C.land' h4) ⟨n2.le, le_rfl⟩ Subset.rfl).1
                  hO).2.trans
            (H.l_io j H.hs').2.2)
    · exact
        hz.2
          ((H.G_iff j (hE H.y'f H.x_ne' H.L.A.l₃ h4) ⟨by linarith, by linarith⟩
                Subset.rfl).2
            ⟨i2.1.2, by linarith [i1.2.1]⟩)
    · exact
        hz.2
          ((H.G_iff j (hE H.y'f H.x_ne' H.L.A.l₄ h4) ⟨by linarith, by linarith⟩
                Subset.rfl).2
            ⟨by linarith [i2.1.2], i1.2.1⟩)
  obtain ⟨θ, hθ⟩ := (H.rs4.union (H.rsJ j)).has H.hc (z := z) fun h' => h'.elim h4 h
  obtain ⟨k, hk⟩ :=
    (hθ.sec H.hc (H.xf _) ((o.1.trans o.2.1).trans o.2.2) (by linarith [i1.1.1, i2.2.2])
          (H.out j).1 (H.out j).2 (subset_union_right.trans subset_union_right)).1
      hO
  have hθ' := hθ.add H.hc k
  have hG :=
    mt
      (H.G_iff j hθ' ⟨by linarith [i1.1.1, hk.1], by linarith [i2.2.2, hk.2]⟩
          subset_union_right).2
      hz.2
  refine H.of_rep hθ' subset_union_left ?_
  rcases le_or_gt (θ + k) (hh t (P * (j + 1)) s') with h5 | h5
  · exact Or.inl ⟨by linarith [i1.1.1, hk.1], by linarith [i2.1.2]⟩
  · exact
      Or.inr
        ⟨by linarith [i1.2.1, le_of_not_gt fun h6 => hG ⟨h5, h6⟩], by
          linarith [i2.2.2, hk.2]⟩

/-- **the band in angles** -/
lemma B_iff {E : Set ℂ} {z : ℂ} {θ : ℝ} (j : ℕ) (h : Has c E z θ) (hθ : θ ∈ Icc t t')
    (hE : RR j ⊆ E) :
    z ∈ BB j ↔
      θ ∈ Ioo (hh t (P * (j + 1)) s) (hh t (P * (j + 1)) s') ∨
        θ ∈ Ioo (hh t' (P * (j + 1)) s) (hh t' (P * (j + 1)) s') :=
  by
  have o := H.ord j
  constructor
  · intro hz
    have h1 := (H.O_iff j h hθ hE).1 (H.B_off hz fun h' => h.1 (hE h'))
    have h2 := mt (H.G_iff j h hθ hE).2 hz.2
    have e1 := h.ne (s := hh t (P * (j + 1)) s') (fun w hw => hE (Or.inl (Or.inl hw)))
    have e2 := h.ne (s := hh t' (P * (j + 1)) s) (fun w hw => hE (Or.inl (Or.inr hw)))
    rcases lt_or_gt_of_ne e1 with h3 | h3
    · exact Or.inl ⟨h1.1, h3⟩
    · exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt fun h4 => h2 ⟨h3, h4⟩) e2.symm, h1.2⟩
  · intro h1
    refine ⟨subset_closure ((H.O_iff j h hθ hE).2 ?_), fun h2 => ?_⟩
    · rcases h1 with h1 | h1
      exacts [⟨h1.1, h1.2.trans (o.2.1.trans o.2.2)⟩, ⟨(o.1.trans o.2.1).trans h1.1, h1.2⟩]
    · have h3 := (H.G_iff j h hθ hE).1 h2
      rcases h1 with h1 | h1
      exacts [lt_asymm h1.2 h3.1, lt_asymm h1.1 h3.2]

/-- **the sectors increase** -/
lemma cl_G (j : ℕ) : closure (GG j) ⊆ GG (j + 1) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have o := H.ord j; have o' := H.ord' j
  exact
    cl_grow H.hc (H.xf _) (H.xf _) (fun h => by have := H.inj h; omega) (o'.1.trans_lt o.1)
      o.2.1 (o.2.2.trans_le o'.2)
      (by linarith [(H.l_io (j + 1) H.hs').1.1, (H.l_io (j + 1) H.hs).2.2]) (H.inn j).1
      (H.inn j).2 (H.inn (j + 1)).1 (H.inn (j + 1)).2

lemma cl_GO (j : ℕ) : closure (GG j) ⊆ OO j :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have o := H.ord j
  exact
    cl_grow H.hc (H.xf _) (H.xf _) (fun h => by have := H.inj h; omega) o.1 o.2.1 o.2.2
      (by linarith [(H.l_io j H.hs).1.1, (H.l_io j H.hs').2.2]) (H.inn j).1 (H.inn j).2
      (H.out j).1 (H.out j).2

lemma O_G (j : ℕ) : OO j ⊆ GG (j + 1) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have o := H.ord j; have o' := H.ord' j
  exact
    sec_grow H.dy Tn.hyps.jan (H.xf _) (H.xf _) o'.1 ((o.1.trans o.2.1).trans o.2.2) o'.2
      (by linarith [(H.l_io (j + 1) H.hs').1.1, (H.l_io (j + 1) H.hs).2.2]) (H.out j).1
      (H.out j).2 (H.inn (j + 1)).1 (H.inn (j + 1)).2

lemma G_mono {i j : ℕ} (h : i ≤ j) : GG i ⊆ GG j :=
  monotone_nat_of_le_succ (fun j => subset_closure.trans (H.cl_G j)) h

/-- **the points of the band off a set of rays are dense in it** -/
lemma B_dense (j : ℕ) {E : Set ℂ} (hE : Rs c E) : BB j ⊆ closure (BB j ∩ Eᶜ) := fun z hz =>
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have hV : IsOpen (OO j ∩ (closure (GG j))ᶜ) :=
    (H.op_O j).inter isClosed_closure.isOpen_compl
  have h1 : OO j ∩ (closure (GG j))ᶜ ⊆ BB j := fun w hw =>
    ⟨subset_closure hw.1, fun h => hw.2 (subset_closure h)⟩
  suffices h : z ∈ closure (OO j ∩ (closure (GG j))ᶜ) from
    closure_minimal
      (((hE.dense H.hc).open_subset_closure_inter hV).trans
        (closure_mono (inter_subset_inter_left _ h1)))
      isClosed_closure h
  by_cases h2 : z ∈ closure (GG j)
  · have hf :=
      sec_front (H.op_G j)
        (show z ∈ frontier (GG j) from ⟨h2, fun h'' => hz.2 (interior_subset h'')⟩)
    refine
      (H.op_O j).inter_closure
        ⟨H.cl_GO j h2, ?_⟩
          -- the other sector at `x j`
    have o := H.ord j
    have i1 := H.l_io j H.hs'; have i2 := H.l_io j H.hs
    have l1 : Ld (Rb c) (hh t (P * (j + 1)) s' + 1) (x j) := by
      simpa using H.dy.ld_add 1 (H.inn j).1
    have hS :
      Sec (Rb c) (x j) (hh t' (P * (j + 1)) s) (hh t (P * (j + 1)) s' + 1) ⊆
        (closure (GG j))ᶜ :=
      by
      have ho :
        IsOpen (Sec (Rb c) (x j) (hh t' (P * (j + 1)) s) (hh t (P * (j + 1)) s' + 1)) :=
        ((H.dy.ry_closed (H.inn j).2).union
            (H.dy.ry_closed l1)).isOpen_compl.connectedComponentIn
      refine disjoint_left.1 (Disjoint.closure_right ?_ ho)
      refine disjoint_left.2 fun w hw hw' => ?_
      have hw₀ := connectedComponentIn_subset _ _ hw'
      obtain ⟨θ, hθ⟩ :=
        ((Rs.ray H.hc (H.xf j) (H.inn j).1).union (Rs.ray H.hc (H.xf j) (H.inn j).2)).has
          H.hc hw₀
      obtain ⟨k, hk⟩ :=
        (hθ.sec H.hc (H.xf j) o.2.1 (by linarith [i1.1.1, i2.2.2]) (H.inn j).1 (H.inn j).2
              Subset.rfl).1
          hw'
      obtain ⟨k', hk'⟩ :=
        (hθ.sec H.hc (H.xf j) (by linarith [i1.1.1, i2.2.2]) (by linarith) (H.inn j).2 l1
              (by
                rw [show hh t (P * (j + 1)) s' + 1 = hh t (P * (j + 1)) s' + ((1 : ℤ) : ℝ)
                    by push_cast; ring,
                  H.dy.ry_add, union_comm])).1
          hw
      have h5 : (0 : ℝ) < k' - k := by linarith [hk.2, hk'.1]
      have h6 : (k' : ℝ) - k < 1 := by linarith [hk.1, hk'.2]
      have h5 : (0 : ℤ) < k' - k := by exact_mod_cast h5
      have h6 : k' - k < (1 : ℤ) := by exact_mod_cast h6
      omega
    refine
      closure_mono hS
        ?_
          -- points of the two rays are limits
    have key :
      ∀ θ,
        θ = hh t (P * (j + 1)) s' + 1 ∨ θ = hh t' (P * (j + 1)) s →
          ∀ u,
            0 < u →
              Rb c θ u ∈
                closure
                  (Sec (Rb c) (x j) (hh t' (P * (j + 1)) s) (hh t (P * (j + 1)) s' + 1)) :=
      fun θ hθ u hu =>
      by
      have h1 : ContinuousAt (fun θ' : ℝ => Rb c θ' u) θ :=
        (H.dy.cont.continuousAt
              ((isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (θ, u)) ⟨mem_univ _, hu⟩)).comp
          (f := fun θ' : ℝ => (θ', u)) (by fun_prop)
      have hlt : hh t' (P * (j + 1)) s < hh t (P * (j + 1)) s' + 1 := by
        linarith [i1.1.1, i2.2.2]
      refine
        h1.continuousWithinAt.mem_closure (s :=
          Ioo (hh t' (P * (j + 1)) s) (hh t (P * (j + 1)) s' + 1)) ?_ fun θ' h' =>
          H.dy.mem_sec (H.xf j) hlt (by linarith [o.2.1]) h' hu
      rw [closure_Ioo hlt.ne]; rcases hθ with rfl | rfl
      exacts [⟨hlt.le, le_rfl⟩, ⟨le_rfl, hlt.le⟩]
    have key2 :
      ∀ θ,
        (θ = hh t (P * (j + 1)) s' + 1 ∨ θ = hh t' (P * (j + 1)) s) →
          Ld (Rb c) θ (x j) →
            ry (Rb c) (x j) θ ⊆
              closure
                (Sec (Rb c) (x j) (hh t' (P * (j + 1)) s) (hh t (P * (j + 1)) s' + 1)) :=
      by
      rintro θ hθ l _ (rfl | ⟨u, hu, rfl⟩)
      · exact
          isClosed_closure.mem_of_tendsto l
            (by filter_upwards [self_mem_nhdsWithin] with u hu using key θ hθ u hu)
      · exact key θ hθ u hu
    rcases hf with hf | hf
    · refine key2 _ (Or.inl rfl) l1 ?_
      rwa [show hh t (P * (j + 1)) s' + 1 = hh t (P * (j + 1)) s' + ((1 : ℤ) : ℝ) by
          push_cast; ring,
        H.dy.ry_add]
    · exact key2 _ (Or.inr rfl) (H.inn j).2 hf
  · have :=
      isClosed_closure.isOpen_compl.inter_closure (s := (closure (GG j))ᶜ) (t := OO j)
        ⟨h2, hz.1⟩
    rwa [inter_comm] at this

/-! ### `f^P` on the bands -/

/--
**Two points of the strip with opposite images under `f^{P-1}` are not on the same side.** `τ, τ'`
are the two ends `t, t'` in one of the two orders.
-/
theorem not_two {τ τ' : ℝ} {A A' k : ℤ} (h1 : 2 ^ P * τ = τ + A) (h2 : 2 ^ P * τ' = τ' + A')
    (h3 : A' - A = 2 * k + 1) {q : ℂ} (hq : q ∈ fill c) (l1 : Ld (Rb c) (hh τ P s) q)
    (l2 : Ld (Rb c) (hh τ' P s') q) :
    ∃ E,
      Rs c E ∧
        ∀ z z' u u',
          Has c E z u →
            Has c E z' u' →
              (f c)^[P - 1] z' = -(f c)^[P - 1] z →
                (∃ σ ∈ Ioo t t', u = hh τ P σ ∧ σ < s ∨ u = hh τ' P σ ∧ s' < σ) →
                  (∃ σ ∈ Ioo t t', u' = hh τ P σ ∧ σ < s ∨ u' = hh τ' P σ ∧ s' < σ) →
                    False :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have X := H.dy
  have hc := H.hc
  have hs := H.hs; have hs' := H.hs'; have ss := H.ss
  have hP : (2 : ℝ) ^ P = 2 ^ (P - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel H.L.hn]
  have e1 : ∀ σ, 2 ^ (P - 1) * hh τ P σ = (σ + A) / 2 :=
    fun σ => by unfold hh; rw [hP] at h1 ⊢; field_simp; linarith
  have e2 : ∀ σ, 2 ^ (P - 1) * hh τ' P σ = (σ + A') / 2 := fun σ => by
    unfold hh
    rw [hP] at h2 ⊢; field_simp; linarith
  have h3' : (A' : ℝ) - A = 2 * k + 1 := by exact_mod_cast h3
  set p := (f c)^[P - 1] q with hp
  have hpf : p ∈ fill c := X.mem_iter hq _
  have la : Ld (Rb c) ((s' + A') / 2) p := by have := X.ld_iter l2 (P - 1); rwa [e2] at this
  have lb : Ld (Rb c) ((s + A' + 1) / 2) p := by
    have := X.ld_add (k + 1) (X.ld_iter l1 (P - 1));
    rwa [e1,
      show (s + A) / 2 + ((k + 1 : ℤ) : ℝ) = (s + A' + 1) / 2 by push_cast; linarith] at
      this
  have hab : (s' + A') / 2 < (s + A' + 1) / 2 := by linarith [hs.1, hs'.2]
  set W := ry (Rb c) p ((s' + A') / 2) ∪ ry (Rb c) p ((s + A' + 1) / 2) with hW
  have hWr : Rs c W :=
    (Rs.ray hc hpf la).union
      (Rs.ray hc hpf lb)
        -- a point on this side is in the sector at `p`
  have near :
    ∀ z u,
      Has c ((f c)^[P - 1] ⁻¹' W) z u →
        (∃ σ ∈ Ioo t t', u = hh τ P σ ∧ σ < s ∨ u = hh τ' P σ ∧ s' < σ) →
          (f c)^[P - 1] z ∈ Sec (Rb c) p ((s' + A') / 2) ((s + A' + 1) / 2) :=
    fun z u hz ⟨σ, hσ, h⟩ =>
    by
    refine ((hz.iter hc).sec hc hpf hab (by linarith) la lb Subset.rfl).2 ?_
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨k + 1, by rw [e1]; push_cast; constructor <;> linarith [hσ.1, hs'.2]⟩
    · exact ⟨0, by rw [e2]; push_cast; constructor <;> linarith [hσ.2, hs.1]⟩
  refine
    ⟨(f c)^[P - 1] ⁻¹' (W ∪ Neg.neg ⁻¹' W), (hWr.union (hWr.neg hc)).pre hc _,
      fun z z' u u' hz hz' he hu hu' => ?_⟩
  have s1 := near z u (hz.mono (preimage_mono subset_union_left)) hu
  have s2 := near z' u' (hz'.mono (preimage_mono subset_union_left)) hu'
  have hw := hz.iter hc
  rw [he] at s2
  obtain ⟨i, hi⟩ :=
    ((hw.mono subset_union_left).sec hc hpf hab (by linarith) la lb Subset.rfl).1 s1
  obtain ⟨j, hj⟩ :=
    (((hw.mono subset_union_right).neg hc).sec hc hpf hab (by linarith) la lb Subset.rfl).1
      s2
  have h5 : (0 : ℝ) < i - j := by linarith [hi.1, hj.2]
  have h6 : (i : ℝ) - j < 1 := by linarith [hi.2, hj.1]
  have h5 : (0 : ℤ) < i - j := by exact_mod_cast h5
  have h6 : i - j < (1 : ℤ) := by exact_mod_cast h6
  omega

/-- the two cases: near `y` (outside of the band 0) and far from `y` -/
lemma near_far :
    ∃ E,
      Rs c E ∧
        ∀ z z' σ σ',
          σ ∈ Ioo t t' →
            σ' ∈ Ioo t t' →
              (f c)^[P - 1] z' = -(f c)^[P - 1] z →
                ((Has c E z (a₀ σ) ∧ σ < s ∨ Has c E z (b₀ σ) ∧ s' < σ) →
                    (Has c E z' (a₀ σ') ∧ σ' < s ∨ Has c E z' (b₀ σ') ∧ s' < σ') → False) ∧
                  ((Has c E z (b₀ σ) ∧ σ < s ∨ Has c E z (a₀ σ) ∧ s' < σ) →
                    (Has c E z' (b₀ σ') ∧ σ' < s ∨ Has c E z' (a₀ σ') ∧ s' < σ') → False) :=
  by
  obtain ⟨A, hA⟩ := H.L.A.C.per
  obtain ⟨B, hB⟩ := H.L.A.C.per'
  obtain ⟨k, hk⟩ := parity H.L hA hB
  have o := H.out 0; have i := H.inn 0
  simp only [zero_add, mul_one] at o i
  obtain ⟨E₁, r1, h1⟩ := H.not_two hA hB hk (H.xf 1) o.1 o.2
  obtain ⟨E₂, r2, h2⟩ := H.not_two hB hA (k := -k - 1) (by omega) (H.xf 0) i.2 i.1
  refine ⟨E₁ ∪ E₂, r1.union r2, fun z z' σ σ' hσ hσ' he => ⟨fun h h' => ?_, fun h h' => ?_⟩⟩
  · obtain ⟨u, g1, g2⟩ :
      ∃ u, Has c E₁ z u ∧ ∃ σ ∈ Ioo t t', u = a₀ σ ∧ σ < s ∨ u = b₀ σ ∧ s' < σ :=
      h.elim (fun h => ⟨_, h.1.mono subset_union_left, σ, hσ, Or.inl ⟨rfl, h.2⟩⟩) fun h =>
        ⟨_, h.1.mono subset_union_left, σ, hσ, Or.inr ⟨rfl, h.2⟩⟩
    obtain ⟨u', g1', g2'⟩ :
      ∃ u, Has c E₁ z' u ∧ ∃ σ ∈ Ioo t t', u = a₀ σ ∧ σ < s ∨ u = b₀ σ ∧ s' < σ :=
      h'.elim (fun h => ⟨_, h.1.mono subset_union_left, σ', hσ', Or.inl ⟨rfl, h.2⟩⟩)
        fun h => ⟨_, h.1.mono subset_union_left, σ', hσ', Or.inr ⟨rfl, h.2⟩⟩
    exact h1 z z' u u' g1 g1' he g2 g2'
  · obtain ⟨u, g1, g2⟩ :
      ∃ u, Has c E₂ z u ∧ ∃ σ ∈ Ioo t t', u = b₀ σ ∧ σ < s ∨ u = a₀ σ ∧ s' < σ :=
      h.elim (fun h => ⟨_, h.1.mono subset_union_right, σ, hσ, Or.inl ⟨rfl, h.2⟩⟩) fun h =>
        ⟨_, h.1.mono subset_union_right, σ, hσ, Or.inr ⟨rfl, h.2⟩⟩
    obtain ⟨u', g1', g2'⟩ :
      ∃ u, Has c E₂ z' u ∧ ∃ σ ∈ Ioo t t', u = b₀ σ ∧ σ < s ∨ u = a₀ σ ∧ s' < σ :=
      h'.elim (fun h => ⟨_, h.1.mono subset_union_right, σ', hσ', Or.inl ⟨rfl, h.2⟩⟩)
        fun h => ⟨_, h.1.mono subset_union_right, σ', hσ', Or.inr ⟨rfl, h.2⟩⟩
    exact h2 z z' u u' g1 g1' he g2 g2'

lemma a_io {u : ℝ} (hu : u ∈ Ioo t t') : a₀ u ∈ Icc t t' ∧ b₀ u ∈ Icc t t' := by
  have := hh_ioo H.L hu; exact ⟨Ioo_subset_Icc_self this.1, Ioo_subset_Icc_self this.2.1⟩

/-- the sector at `v`, in angles -/
lemma V_iff {E : Set ℂ} {z : ℂ} {u : ℝ} (h : Has c E z u) (hu : u ∈ Ioo t t')
    (hE : ry (Rb c) v s ∪ ry (Rb c) v s' ⊆ E) : z ∈ Sec (Rb c) v s s' ↔ u ∈ Ioo s s' :=
  H.sec_iff h (Ioo_subset_Icc_self hu) H.vf H.hs H.hs' H.ss H.L₂.A.C.land H.L₂.A.C.land' hE

/-- the band 0 in angles -/
lemma B0_iff {E : Set ℂ} {z : ℂ} {u : ℝ} (h : Has c E z (a₀ u) ∨ Has c E z (b₀ u))
    (hu : u ∈ Ioo t t') (hE : RR 0 ⊆ E) : z ∈ BB 0 ↔ u ∈ Ioo s s' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have k1 := hh_in H.L H.hs; have k2 := hh_in H.L H.hs'; have k3 := hh_in H.L hu
  have mi : ∀ {a u w : ℝ}, hh a P u < hh a P w ↔ u < w := fun {a u w} =>
    ⟨fun h => lt_of_not_ge fun h' => absurd (hh_le P h') (not_le.2 h), hh_lt P⟩
  rcases h with h | h
  · rw [H.B_iff 0 h (H.a_io hu).1 hE]; simp only [zero_add, mul_one, mem_Ioo, mi]
    exact ⟨fun h => h.elim id fun h => by linarith [h.1, k1.2.1, k3.1.2], Or.inl⟩
  · rw [H.B_iff 0 h (H.a_io hu).2 hE]; simp only [zero_add, mul_one, mem_Ioo, mi]
    exact ⟨fun h => h.elim (fun h => by linarith [h.2, k2.1.2, k3.2.1]) id, Or.inr⟩

/-- the band `j + 1` in angles -/
lemma Bs_iff {E : Set ℂ} {z : ℂ} {u : ℝ} (j : ℕ) (hu : u ∈ Ioo t t') (hE : RR (j + 1) ⊆ E) :
    (Has c E z (a₀ u) →
        (z ∈ BB (j + 1) ↔ u ∈ Ioo (hh t (P * (j + 1)) s) (hh t (P * (j + 1)) s'))) ∧
      (Has c E z (b₀ u) →
        (z ∈ BB (j + 1) ↔ u ∈ Ioo (hh t' (P * (j + 1)) s) (hh t' (P * (j + 1)) s'))) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have k1 := hh_in H.L (H.l_io j H.hs).1; have k2 := hh_in H.L (H.l_io j H.hs').1;
  have k1' := hh_in H.L (H.l_io j H.hs).2; have k2' := hh_in H.L (H.l_io j H.hs').2;
  have k3 := hh_in H.L hu
  have mi : ∀ {a u w : ℝ}, hh a P u < hh a P w ↔ u < w := fun {a u w} =>
    ⟨fun h => lt_of_not_ge fun h' => absurd (hh_le P h') (not_le.2 h), hh_lt P⟩
  constructor <;> intro h
  · rw [H.B_iff (j + 1) h (H.a_io hu).1 hE]; simp only [hh_succ, mem_Ioo, mi]
    exact ⟨fun h => h.elim id fun h => by linarith [h.1, k1'.2.1, k3.1.2], Or.inl⟩
  · rw [H.B_iff (j + 1) h (H.a_io hu).2 hE]; simp only [hh_succ, mem_Ioo, mi]
    exact ⟨fun h => h.elim (fun h => by linarith [h.2, k2.1.2, k3.2.1]) id, Or.inr⟩

/-- **the band 0 is mapped into the closed sector at `v`** -/
theorem B_zero : MapsTo (f c)^[P] (BB 0) (closure (Sec (Rb c) v s s')) :=
  by
  have hE := (H.rs4.union (H.rsJ 0)).union (H.rsv.pre H.hc P)
  have h1 :
    MapsTo (f c)^[P] (BB 0 ∩ (R₄ ∪ RR 0 ∪ (f c)^[P] ⁻¹' (ry (Rb c) v s ∪ ry (Rb c) v s'))ᶜ)
      (Sec (Rb c) v s s') :=
    fun z ⟨hz, hz'⟩ => by
    obtain ⟨θ, hθ⟩ := hE.has H.hc hz'
    obtain ⟨u, hu, h⟩ := H.rep hθ (subset_union_left.trans subset_union_left) (H.B_sub 0 hz)
    exact
      (H.V_iff (H.stepA (h.imp (·.mono subset_union_right) (·.mono subset_union_right))) hu
            Subset.rfl).2
        ((H.B0_iff h hu (subset_union_right.trans subset_union_left)).1 hz)
  exact fun z hz => h1.closure (Pseudo.f_iter_diff c P).continuous (H.B_dense 0 hE hz)

/-- **it is the preimage of this sector in the strip** -/
theorem B_zero_of {z : ℂ} (hz : z ∈ S') (hz' : (f c)^[P] z ∈ closure (Sec (Rb c) v s s')) :
    z ∈ BB 0 := by
  have hE := (H.rs4.union (H.rsJ 0)).union (H.rsv.pre H.hc P)
  refine
    closure_minimal ?_ (H.cl_B 0)
      (clos_of (Pseudo.isOpenMap_iter c P) (Pseudo.f_iter_diff c P).continuous H.op_S
        H.rsv.closed.isOpen_compl.connectedComponentIn (hE.dense H.hc) hz hz')
  rintro w ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨θ, hθ⟩ := hE.has H.hc h3
  obtain ⟨u, hu, h⟩ := H.rep hθ (subset_union_left.trans subset_union_left) h1
  exact
    (H.B0_iff h hu (subset_union_right.trans subset_union_left)).2
      ((H.V_iff (H.stepA (h.imp (·.mono subset_union_right) (·.mono subset_union_right))) hu
            Subset.rfl).1
        h2)

/-- **the band `j + 1` is mapped into the band `j`** -/
theorem B_maps (j : ℕ) : MapsTo (f c)^[P] (BB (j + 1)) (BB j) :=
  by
  have hE := (H.rs4.union (H.rsJ (j + 1))).union ((H.rsJ j).pre H.hc P)
  have h1 :
    MapsTo (f c)^[P] (BB (j + 1) ∩ (R₄ ∪ RR (j + 1) ∪ (f c)^[P] ⁻¹' RR j)ᶜ) (BB j) :=
    fun z ⟨hz, hz'⟩ => by
    obtain ⟨θ, hθ⟩ := hE.has H.hc hz'
    obtain ⟨u, hu, h⟩ := H.rep hθ (subset_union_left.trans subset_union_left) (H.B_sub _ hz)
    refine
      (H.B_iff j (H.stepA (h.imp (·.mono subset_union_right) (·.mono subset_union_right)))
            (Ioo_subset_Icc_self hu) Subset.rfl).2
        ?_
    have h4 :=
      H.Bs_iff j hu (z := z)
        (subset_union_right.trans subset_union_left :
          RR (j + 1) ⊆ R₄ ∪ RR (j + 1) ∪ (f c)^[P] ⁻¹' RR j)
    exact h.imp (fun h => (h4.1 h).1 hz) fun h => (h4.2 h).1 hz
  have h2 := h1.closure (Pseudo.f_iter_diff c P).continuous
  rw [(H.cl_B j).closure_eq] at h2
  exact fun z hz => h2 (H.B_dense _ hE hz)

lemma ctx : ∃ Φ b ε N, Pb.Ctx c P y t t' y' K Φ b ε N := H.L.X

/-- a point of the strip has an opposite one -/
lemma opp {z : ℂ} (hz : z ∈ S') : ∃ z' ∈ S', (f c)^[P - 1] z' = -(f c)^[P - 1] z := by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  refine X.sec_surj ?_
  rw [mem_preimage, f_neg, Pb.Ctx.f_pred H.L.hn]; exact H.L.maps hz

/-- **the band `j + 1` is mapped onto the band `j`** -/
theorem B_surj (j : ℕ) : SurjOn (f c)^[P] (BB (j + 1)) (BB j) := by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  obtain ⟨E₀, r0, h0⟩ := H.near_far
  have hE := ((H.rs4.union (H.rsJ (j + 1))).union (((H.rsJ j).union H.rsv).pre H.hc P)).union r0
  set E := (R₄ ∪ RR (j + 1) ∪ (f c)^[P] ⁻¹' (RR j ∪ (ry (Rb c) v s ∪ ry (Rb c) v s'))) ∪ E₀ with hEd
  have e4 : R₄ ⊆ E := (subset_union_left.trans subset_union_left).trans subset_union_left
  have eJ : RR (j + 1) ⊆ E := (subset_union_right.trans subset_union_left).trans subset_union_left
  have eP : (f c)^[P] ⁻¹' (RR j ∪ (ry (Rb c) v s ∪ ry (Rb c) v s')) ⊆ E :=
      subset_union_right.trans subset_union_left
  have e0 : E₀ ⊆ E := subset_union_right
  have hcl : IsClosed ((f c)^[P] '' BB (j + 1)) := (Pb.proper_iter c P).isClosedMap _ (H.cl_B _)
  refine fun w hw => closure_minimal ?_ hcl (H.B_dense j (hE.img H.hc P) hw)
  rintro w ⟨hw, hw'⟩
  -- a preimage in the strip, and the opposite one
  obtain ⟨u, hu⟩ := f_surj (c := c) w
  obtain ⟨z, hz, rfl⟩ := X.sec_surj (show f c u ∈ Sec (Rb c)
    y t t' by rw [hu]; exact H.L.sub (H.B_sub j hw))
  rw [Pb.Ctx.f_pred H.L.hn] at hu
  obtain ⟨z', hz', he⟩ := H.opp hz
  have hu' : (f c)^[P] z' = w := by rw [← Pb.Ctx.f_pred H.L.hn, he, f_neg, Pb.Ctx.f_pred H.L.hn, hu]
  have o := H.ord₀ j
  have o' := H.ord j
  -- each of the two is in the band, or far from `y`
  have key : ∀ z ∈ S', (f c)^[P] z = w → z ∈ BB (j + 1) ∨ ∃ σ ∈ Ioo t t', Has c E₀ z (b₀ σ)
      ∧ σ < s ∨ Has c E₀ z (a₀ σ) ∧ s' < σ := fun z hz hzw => by
    have hzE : z ∉ E := fun h => hw' ⟨z, h, hzw⟩
    obtain ⟨θ, hθ⟩ := hE.has H.hc hzE
    obtain ⟨σ, hσ, h⟩ := H.rep hθ e4 hz
    have hσw := H.stepA (h.imp (·.mono eP) (·.mono eP))
    rw [hzw] at hσw
    have h4 := H.Bs_iff j hσ (z := z) eJ
    rcases h with h | h <;> rcases (H.B_iff j hσw (Ioo_subset_Icc_self hσ) subset_union_left).1 hw
        with h5 | h5
    · exact Or.inl ((h4.1 h).2 h5)
    · exact Or.inr ⟨σ, hσ, Or.inr ⟨h.mono e0, o.2.trans_lt h5.1⟩⟩
    · exact Or.inr ⟨σ, hσ, Or.inl ⟨h.mono e0, h5.2.trans_le o.1⟩⟩
    · exact Or.inl ((h4.2 h).2 h5)
  rcases key z hz hu with h1 | ⟨σ, hσ, h1⟩
  · exact ⟨z, h1, hu⟩
  rcases key z' hz' hu' with h2 | ⟨σ', hσ', h2⟩
  · exact ⟨z', h2, hu'⟩
  exact ((h0 z z' σ σ' hσ hσ' he).2 h1 h2).elim

/-- **and injectively** -/
theorem B_inj (j : ℕ) : InjOn (f c)^[P] (BB (j + 1)) := fun z hz z' hz' h => by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  by_contra hne
  have hzS := H.B_sub _ hz; have hzS' := H.B_sub _ hz'
  have he : (f c)^[P - 1] z' = -(f c)^[P - 1] z := by
    rw [← Pb.Ctx.f_pred H.L.hn, ← Pb.Ctx.f_pred H.L.hn] at h
    rcases f_sq.1 h.symm with h1 | h1
    · exact absurd (X.sec_inj hzS' hzS h1).symm hne
    · exact h1
  obtain ⟨E₀, r0, h0⟩ := H.near_far
  -- the exceptional sets for the second point, and for the first one
  have hE' := ((H.rs4.union (H.rsJ 0)).union (H.rsv.pre H.hc P)).union r0
  set E' := (R₄ ∪ RR 0 ∪ (f c)^[P] ⁻¹' (ry (Rb c) v s ∪ ry (Rb c) v s')) ∪ E₀ with hEd'
  have hE := (((H.rs4.union (H.rsJ (j + 1))).union (H.rsv.pre H.hc P)).union r0).union (((hE'.img
      H.hc (P - 1)).neg H.hc).pre H.hc (P - 1))
  set E := (R₄ ∪ RR (j + 1) ∪ (f c)^[P] ⁻¹' (ry (Rb c) v s ∪ ry (Rb c) v s')) ∪ E₀ ∪ (f c)^[P - 1]
      ⁻¹' (Neg.neg ⁻¹' ((f c)^[P - 1] '' E')) with hEd
  -- near the second point: the points of the strip that are not before the place 0
  set O := S' ∩ (closure (GG 0))ᶜ with hO
  have hOo : IsOpen O := H.op_S.inter isClosed_closure.isOpen_compl
  have hzO : z' ∈ O := ⟨hzS', fun h => hz'.2 (H.G_mono (Nat.le_add_left 1 j) (H.cl_G 0 h))⟩
  have hV : IsOpen ((f c)^[P - 1] ⁻¹' (Neg.neg ⁻¹' ((f c)^[P - 1] '' O))) :=
      (((Pseudo.isOpenMap_iter c (P - 1)) _ hOo).preimage continuous_neg).preimage
      (Pseudo.f_iter_diff c (P - 1)).continuous
  obtain ⟨w, hwV, hwB, hwE⟩ := mem_closure_iff.1 (H.B_dense (j + 1) hE hz) _ hV ⟨z', hzO, he⟩
  obtain ⟨w', ⟨hwS', hwG⟩, hww⟩ := hwV
  have hwE' : w' ∉ E' := fun h => hwE (Or.inr ⟨w', h, hww⟩)
  obtain ⟨θ, hθ⟩ := hE.has H.hc hwE
  obtain ⟨σ, hσ, h1⟩ := H.rep hθ (((subset_union_left.trans subset_union_left).trans
      subset_union_left).trans subset_union_left) (H.B_sub _ hwB)
  obtain ⟨θ', hθ'⟩ := hE'.has H.hc hwE'
  obtain ⟨σ', hσ', h2⟩ := H.rep hθ' ((subset_union_left.trans subset_union_left).trans
      subset_union_left) hwS'
  have o := H.ord₀ j
  have e0 : E₀ ⊆ E := subset_union_right.trans subset_union_left
  have eJ : RR (j + 1) ⊆ E := ((subset_union_right.trans subset_union_left).trans
      subset_union_left).trans subset_union_left
  have eP : (f c)^[P] ⁻¹' (ry (Rb c) v s ∪ ry (Rb c) v s') ⊆ E := (subset_union_right.trans
      subset_union_left).trans subset_union_left
  have eJ' : RR 0 ⊆ E' := (subset_union_right.trans subset_union_left).trans subset_union_left
  have eP' : (f c)^[P] ⁻¹' (ry (Rb c) v s ∪ ry (Rb c) v s') ⊆ E' := subset_union_right.trans
      subset_union_left
  have h4 := H.Bs_iff j hσ (z := w) eJ
  have n1 : Has c E₀ w (a₀ σ) ∧ σ < s ∨ Has c E₀ w (b₀ σ) ∧ s' < σ := h1.imp (fun h => ⟨h.mono e0,
      ((h4.1 h).1 hwB).2.trans_le o.1⟩) fun h => ⟨h.mono e0, o.2.trans_lt ((h4.2 h).1 hwB).1⟩
  -- the second point is not in the band 0
  have hf : (f c)^[P] w' = (f c)^[P] w := by rw [← Pb.Ctx.f_pred H.L.hn, hww, f_neg,
      Pb.Ctx.f_pred H.L.hn]
  have m1 : σ' ∉ Ioo s s' := fun h => by
    have g1 := (H.V_iff (H.stepA (h2.imp (·.mono eP') (·.mono eP'))) hσ' Subset.rfl).2 h
    rw [hf] at g1
    have g2 := (H.V_iff (H.stepA (h1.imp (·.mono eP) (·.mono eP))) hσ Subset.rfl).1 g1
    rcases n1 with n1 | n1
    exacts [lt_asymm n1.2 g2.1, lt_asymm n1.2 g2.2]
  have hσne : σ' ≠ s ∧ σ' ≠ s' := by
    have := H.stepA (h2.imp (·.mono eP') (·.mono eP'))
    exact ⟨this.ne subset_union_left, this.ne subset_union_right⟩
  have k3 := hh_in H.L hσ'; have k1 := hh_in H.L H.hs; have k2 := hh_in H.L H.hs'
  obtain ⟨m1, m2, m3, m4, m5⟩ := nums H.L
  have n2 : Has c E₀ w' (a₀ σ') ∧ σ' < s ∨ Has c E₀ w' (b₀ σ') ∧ s' < σ' := by
    rcases h2 with h | h
    · refine Or.inl ⟨h.mono subset_union_right, lt_of_not_ge fun h5 => ?_⟩
      have h6 : s' < σ' := lt_of_not_ge fun h6 => ‹σ' ∉ Ioo s s'› ⟨lt_of_le_of_ne h5 hσne.1.symm,
          lt_of_le_of_ne h6 hσne.2⟩
      refine hwG (subset_closure ((H.G_iff 0 h (H.a_io hσ').1 eJ').2 ?_))
      simp only [zero_add, mul_one]; exact ⟨hh_lt P h6, by linarith [k3.1.2, k1.2.1]⟩
    · refine Or.inr ⟨h.mono subset_union_right, lt_of_not_ge fun h5 => ?_⟩
      have h6 : σ' < s := lt_of_not_ge fun h6 => ‹σ' ∉ Ioo s s'› ⟨lt_of_le_of_ne h6 hσne.1.symm,
          lt_of_le_of_ne h5 hσne.2⟩
      refine hwG (subset_closure ((H.G_iff 0 h (H.a_io hσ').2 eJ').2 ?_))
      simp only [zero_add, mul_one]; exact ⟨by linarith [k3.2.1, k2.1.2], hh_lt P h6⟩
  exact (h0 w w' σ σ' hσ hσ' hww).1 n1 n2

end Cx
end MLC.Wv
