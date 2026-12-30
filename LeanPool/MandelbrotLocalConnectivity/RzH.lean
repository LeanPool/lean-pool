/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuO

/-! # The sheets of a chain in the disk of the bush `i`

The general version of `BuI`, `BuK` (`gs_facts`), `BuP` (`sheet_ends'`), which are for the bush
`1`: here `1 ≤ i ≤ n N` is arbitrary, and the sheet is `f^(κ-1)` of `shd c τ e`, `κ = kap (n N) i
j` = the number of the hole.
* `ODi`, `WDi`: the plane less the other bushes (and the other holes), with one ray at each;
* `shi_off`: the sheet of the hole `j` is in `WDi j`;
* `sheet_ends_at`: **every lift of the sheet from the base point ends in the strip `CL` of the
  hole**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt MLC.Rg
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Bus

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the bushes of level `N` other than the bush `i` -/
abbrev J₁ (n : ℕ → ℕ) (N i : ℕ) := {l : ℕ // l < n N ∧ l % n N ≠ i % n N}

instance (n : ℕ → ℕ) (N i : ℕ) : Finite (J₁ n N i) :=
  Finite.of_injective (fun i => (⟨i.val, i.property.1⟩ : Fin (n N))) fun i j h =>
    Subtype.ext (by simpa using h)

section data
variable (c n N t y) (i : ℕ)
/-- The first-level bush indexed among the bushes away from the chosen one. -/
def ai₁ (l : J₁ n N i) : Set ℂ := Bsh c (n N) (n (N + 1)) l
/-- The cusp of that first-level bush. -/
def zi₁ (l : J₁ n N i) : ℂ := cu c (n (N + 1)) (y (N + 1)) l
/-- The external angle selected at that first-level cusp. -/
def fi₁ (l : J₁ n N i) : ℝ := 2 ^ (l.val + (n (N + 1) - 1)) * t (N + 1)
/-- The bush corresponding to an excluded hole of the chosen bush. -/
def ai₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : Set ℂ := Yp c (n N) (n (N + 1)) (n (N + 2)) i j.val
/-- The cusp of the next-level bush at that hole. -/
def zi₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : ℂ := cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j.val)
/-- The external angle at the next-level cusp of the chosen bush. -/
def fi₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : ℝ := 2 ^ (kap (n N) i j.val + (n (N + 2) - 1)) * t (N + 2)
/-- the removed sets -/
def Sl₁ : Set ℂ := SltR c (ai₁ c n N i) (zi₁ c n N y i) (fi₁ n N t i)
/-- The excluded bushes from the two levels with their landing rays and high-potential region. -/
def Sl₂ {q : ℕ} (k : ZMod q) : Set ℂ :=
  SltR c (Sum.elim (ai₁ c n N i) (ai₂ c n N i (k := k)))
    (Sum.elim (zi₁ c n N y i) (zi₂ c n N y i)) (Sum.elim (fi₁ n N t i) (fi₂ n N t i))
/-- the component of the base point in the plane less the other bushes of level `N`, with rays -/
def ODi : Set ℂ := connectedComponentIn (Sl₁ c n N t y i)ᶜ (cu c (n (N + 1)) (y (N + 1)) i)
/-- the same without the holes other than `k` -/
def WDi {q : ℕ} (k : ZMod q) : Set ℂ :=
  connectedComponentIn (Sl₂ c n N t y i k)ᶜ (cu c (n (N + 1)) (y (N + 1)) i)
end data

variable (C : Chain c (N + 2) n t t' ρ y) {i : ℕ}
include C

lemma slti₁ (i : ℕ) : SltD c (ai₁ c n N i) (zi₁ c n N y i) (fi₁ n N t i) :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  exact
    ⟨L.dyn, fun i => (bsh_c C' i.val).cpt, fun i => (bsh_c C' i.val).conn.isPreconnected,
      fun i => cu_mem C' i.val, fun i =>
      by
      have := L.ld_u (i.val + (n (N + 1) - 1))
      rwa [Function.iterate_add_apply] at this⟩

lemma slti₂ (i : ℕ) {q : ℕ} (k : ZMod q) :
    SltD c (Sum.elim (ai₁ c n N i) (ai₂ c n N i (k := k)))
      (Sum.elim (zi₁ c n N y i) (zi₂ c n N y i)) (Sum.elim (fi₁ n N t i) (fi₂ n N t i)) :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 2) (by omega) le_rfl
  have H := slti₁ C i
  refine ⟨H.X, ?_, ?_, ?_, ?_⟩ <;> rintro (i | j)
  · exact H.cpt i
  · exact (bsh_c C _).cpt
  · exact H.conn i
  · exact (bsh_c C _).conn.isPreconnected
  · exact H.mem i
  · exact cu_mem C _
  · exact H.land i
  · have := L.ld_u (kap (n N) i j.val + (n (N + 2) - 1))
    rwa [Function.iterate_add_apply] at this

omit C in
lemma sli_sub {q : ℕ} (k : ZMod q) : Sl₁ c n N t y i ⊆ Sl₂ c n N t y i k :=
  by
  refine union_subset_union_right _ (iUnion_subset fun l => ?_)
  exact
    subset_iUnion
      (fun l : J₁ n N i ⊕ I₂ k =>
        Sum.elim (ai₁ c n N i) (ai₂ c n N i) l ∪
          ry (Rb c) (Sum.elim (zi₁ c n N y i) (zi₂ c n N y i) l)
            (Sum.elim (fi₁ n N t i) (fi₂ n N t i) l))
      (Sum.inl l)

omit C in
lemma wi_sub_o {q : ℕ} (k : ZMod q) : WDi c n N t y i k ⊆ ODi c n N t y i :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (sli_sub k))

/-- the bush `i` avoids the first set -/
lemma xi_off {z : ℂ} (hz : z ∈ Bsh c (n N) (n (N + 1)) i) : z ∉ Sl₁ c n N t y i := by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  exact (slti₁ C i).off (bsh_fill C i hz) fun l h => l.property.2 ((bsh_mem C' h).1 hz)

lemma αi_mem : cu c (n (N + 1)) (y (N + 1)) i ∈ Bsh c (n N) (n (N + 1)) i :=
  cu_mem (pred' C (by omega) : Chain c (N + 1) n t t' ρ y) i

lemma oi_nd : Nd (ODi c n N t y i) := (slti₁ C i).nd (c_mem C) (xi_off C (αi_mem C))

lemma xi_sub_o : Bsh c (n N) (n (N + 1)) i ⊆ ODi c n N t y i :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  exact
    (bsh_c C' i).conn.isPreconnected.subset_connectedComponentIn (αi_mem C) fun z hz =>
      xi_off C hz

omit C in
lemma oi_sub_om : ODi c n N t y i ⊆ Om c 0 := fun z hz =>
  by
  have h := connectedComponentIn_subset _ _ hz
  rw [Delay.mem_Om, neg_zero, Real.rpow_zero];
  exact not_le.1 fun h1 => h (Or.inl (show 1 ≤ Gr c z from h1))

lemma oi_lit : ODi c n N t y i ∩ Lit c (n (N + 1)) = Bsh c (n N) (n (N + 1)) i :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨xi_sub_o C hz, bsh_lit C' i hz⟩
  obtain ⟨l, hl, h⟩ := (lit_iff C').1 hz.2
  have hl : l < n N := hl
  by_cases h1 : l % n N = i % n N
  · exact (bsh_mem C' h).2 h1
  · exact
      absurd (Or.inr (mem_iUnion.2 ⟨⟨l, hl, h1⟩, Or.inl h⟩))
        (connectedComponentIn_subset _ _ hz.1)

variable {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)

include hq in
/-- the petal `k` avoids the second set -/
lemma qi_off {k : ZMod q} {z : ℂ} (hz : z ∈ Qp c (n N) (n (N + 1)) i k) :
    z ∉ Sl₂ c n N t y i k :=
  by
  have hz1 := qp_sub (N := N + 1) C (by omega) (i := i) k hz
  refine (slti₂ C i k).off (bsh_fill C i hz1) ?_
  rintro (l | j) h
  · exact xi_off C hz1 (Or.inr (mem_iUnion.2 ⟨l, Or.inl h⟩))
  · have h2 := yp_sub (N := N + 1) C (by omega) (i := i) j.val h
    have h3 := qp_meet (N := N + 1) C (by omega) hq (i := i) (Ne.symm j.property) ⟨hz, h2⟩
    have h4 : z = cu c (n (N + 1)) (y (N + 1)) i := h3
    exact cu_off C (by omega) i (h4 ▸ yp_lit C _ h)

omit [NeZero q] in
lemma αi_qp (k : ZMod q) : cu c (n (N + 1)) (y (N + 1)) i ∈ Qp c (n N) (n (N + 1)) i k :=
  cu_qp (N := N + 1) C (by omega) (i := i) k

include hq

lemma wi_nd (k : ZMod q) : Nd (WDi c n N t y i k) :=
  (slti₂ C i k).nd (c_mem C) (qi_off C hq (αi_qp C k))

lemma qi_sub_w (k : ZMod q) : Qp c (n N) (n (N + 1)) i k ⊆ WDi c n N t y i k :=
  (qp_c (N := N + 1) C (by omega) (i := i)
        k).conn.isPreconnected.subset_connectedComponentIn
    (αi_qp C k) fun _ hz => qi_off C hq hz

omit C hq [NeZero q] in
lemma wi_yp {j k : ZMod q} (hj : j ≠ k) :
    Disjoint (WDi c n N t y i k) (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) :=
  disjoint_left.2 fun _ h1 h2 =>
    connectedComponentIn_subset _ _ h1 (Or.inr (mem_iUnion.2 ⟨Sum.inr ⟨j, hj⟩, Or.inl h2⟩))

/-! ## The sheets -/

omit hq [NeZero q] in
/-- the cusp of the bush `i` -/
lemma iter_α_at (h1 : 1 ≤ i) (j : ZMod q) :
    (f c)^[kap (n N) i j - 1] (y (N + 1)) = cu c (n (N + 1)) (y (N + 1)) i :=
  by
  have C1 : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  have hκ : 1 ≤ kap (n N) i j := h1.trans (Nat.le_add_right _ _)
  have := cu_iter (c := c) (n (N + 1)) (y (N + 1)) 1 (kap (n N) i j - 1)
  rw [(cu_one C).1] at this
  rw [this, show 1 + (kap (n N) i j - 1) = kap (n N) i j by omega];
  exact cu_eq C1 (kap_mod j)

omit hq [NeZero q] in
lemma iter_v_at (h1 : 1 ≤ i) (j : ZMod q) :
    (f c)^[kap (n N) i j - 1] (y (N + 2)) = cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) :=
  by
  have hκ : 1 ≤ kap (n N) i j := h1.trans (Nat.le_add_right _ _)
  have := cu_iter (c := c) (n (N + 2)) (y (N + 2)) 1 (kap (n N) i j - 1)
  rw [(cu_one C).2] at this
  rw [this, show 1 + (kap (n N) i j - 1) = kap (n N) i j by omega]

omit C in
lemma kap_lt (h1 : 1 ≤ i) (h2 : i ≤ n N) (j : ZMod q) : kap (n N) i j - 1 < n (N + 1) := by
  have h3 : j.val + 1 ≤ q := j.val_lt
  have h4 : n N * (j.val + 1) ≤ n (N + 1) := hq ▸ Nat.mul_le_mul_left _ h3
  rw [mul_add, mul_one] at h4
  rw [kap]; omega

/-- the base point of the hole `j` is in the strip `κ - 1` -/
lemma zi_strip (h1 : 1 ≤ i) (h2 : i ≤ n N) {y' : ℕ → ℂ} {K : ℕ → Set ℂ}
    (S : Nst c (N + 2) n t t' y y' K) (j : ZMod q) :
    cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) ∈
        Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1))
          (kap (n N) i j - 1) ∧
      cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) ∈ fill c ∧
        ∀ k, cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) ≠ (f c)^[k] (y (N + 1)) :=
  by
  have L := S.lv (N + 1) (by omega) (by omega)
  have L₂ := S.lv (N + 2) (by omega) le_rfl
  have hlt : n (N + 1) < n (N + 2) := S.lt (N + 1) (by omega)
  have hk := kap_lt hq h1 h2 j
  have e1 := (iter_v_at C h1 j).symm
  have h3 := L.in_strip L₂ hlt (kap (n N) i j - 1)
  rw [Nat.mod_eq_of_lt hk, ← e1] at h3
  refine ⟨h3, ?_, fun k => ?_⟩
  · rw [e1]; exact S.y_fill (by omega) le_rfl _
  · rw [e1]; exact L.orb_ne L₂ hlt _ _

variable {τ e : ℝ} (d : Dir (t (N + 1)) (t' (N + 1)) τ e)
include d

/-- **the sheet of the hole `j` is outside the removed sets** and outside `fill c` -/
theorem shi_off (h1 : 1 ≤ i) (h2 : i ≤ n N) (j : ZMod q) {x u : ℝ}
    (hx : x ∈ Ico 0 ((t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1)))
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2 ^ n (N + 1))) :
    (f c)^[kap (n N) i j - 1] (Rb c (τ + e * x) u) ∉ fill c ∧
      (f c)^[kap (n N) i j - 1] (Rb c (τ + e * x) u) ∉ Sl₂ c n N t y i j :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  have X := L.dyn
  have H := slti₂ C i j
  have hk := kap_lt hq h1 h2 j
  have eα := iter_α_at C h1 j
  set k := kap (n N) i j - 1 with hkd
  have e1 : (f c)^[k] (Rb c (τ + e * x) u) = Rb c (2 ^ k * (τ + e * x)) (2 ^ k * u) :=
    X.step_iter _ _ _ hu.1
  have hu' : (0 : ℝ) < 2 ^ k * u := mul_pos (by positivity) hu.1
  have hf : (f c)^[k] (Rb c (τ + e * x) u) ∉ fill c := by rw [e1]; exact X.esc _ _ hu'
  refine ⟨hf, ?_⟩
  have hd :
    (f c)^[k] (Rb c (τ + e * x) u) ∈
        Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) k ∨
      (f c)^[k] (Rb c (τ + e * x) u) = Rb c (2 ^ k * τ) (2 ^ k * u) :=
    by
    rcases hx.1.eq_or_lt with rfl | h0
    · right; rw [e1, mul_zero, add_zero]
    · left
      obtain ⟨z, hz, hz'⟩ :
        Rb c (τ + e * x) u ∈
          Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) 0 :=
        by
        rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := L.near (i := 0) (x := x) (s := u) h0 (by simpa using hx.2) hu.1
          simpa using this
        · have := L.near' (i := 0) (x := x) (s := u) h0 (by simpa using hx.2) hu.1
          simpa [sub_eq_add_neg] using this
      exact ⟨z, hz, by rw [show (f c)^[0] z = z from rfl] at hz'; rw [hz']⟩
  have hα : Ld (Rb c) (2 ^ k * τ) (cu c (n (N + 1)) (y (N + 1)) i) := by
    have := L.dyn.ld_iter (d.land C) k; rwa [eα] at this
  rintro (h3 | h3)
  · have h3 : 1 ≤ Gr c ((f c)^[k] (Rb c (τ + e * x) u)) := h3
    rw [e1, X.gr _ _ hu'] at h3
    have h4 : (2 : ℝ) ^ k ≤ 2 ^ n (N + 1) := pow_le_pow_right₀ one_le_two hk.le
    have h5 := hu.2
    rw [lt_div_iff₀ (by positivity)] at h5
    nlinarith [hu.1]
  obtain ⟨l, h4 | h4⟩ := mem_iUnion.1 h3
  · refine hf ?_
    rcases l with l | l
    · exact bsh_fill C l.val h4
    · exact lit_fill C (yp_lit C _ h4)
  rcases l with l | l
  · -- a ray at another cusp
    have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
    have hl : Ld (Rb c) (fi₁ n N t i l) (zi₁ c n N y i l) := (slti₁ C i).land l
    have e2 : zi₁ c n N y i l = (f c)^[l.val + (n (N + 1) - 1)] (y (N + 1)) := by
      rw [zi₁, cu, Function.iterate_add_apply]
    rcases hd with hd | hd
    · have :=
        L.star_strip hk.le (j := l.val + (n (N + 1) - 1)) (θ := fi₁ n N t i l) (by rwa [← e2])
      rw [← e2] at this
      exact disjoint_left.1 this hd h4
    · rw [hd] at h4
      refine ray_ray X (bsh_fill C l.val ((slti₁ C i).mem l)) (fun e => ?_) hl hα hu' h4
      exact
        l.property.2
          ((bsh_mem C' (cu_mem C' l.val)).1
            (by change zi₁ c n N y i l ∈ _; rw [e]; exact αi_mem C))
  · -- a ray at the base point of another hole
    obtain ⟨g2, g3, g4⟩ := zi_strip C hq h1 h2 S l.val
    have g1 := kap_lt hq h1 h2 l.val
    have hl : Ld (Rb c) (fi₂ n N t i l) (zi₂ c n N y i l) := H.land (Sum.inr l)
    have h5 := L.ray_strip g1.le g3 g2 hl h4
    rcases hd with hd | hd
    · have hne : kap (n N) i l.val - 1 ≠ k := fun h =>
        l.property
          (by
            have hκ : ∀ j' : ZMod q, 1 ≤ kap (n N) i j' := fun j' =>
              h1.trans (Nat.le_add_right _ _)
            have h6 := hκ l.val; have h7 := hκ j
            have h8 : kap (n N) i l.val = kap (n N) i j := by omega
            exact kap_inj (p := n N) (i := i) (h1.trans h2) (by rw [h8]))
      exact disjoint_left.1 (L.strip_disj hne g1 hk) h5 hd
    · rw [hd] at h4; exact ray_ray X g3 (eα ▸ g4 k) hl hα hu' h4

omit hq [NeZero q] in
lemma shi_base (h1 : 1 ≤ i) (j : ZMod q) :
    Tendsto (fun u : ℝ => (f c)^[kap (n N) i j - 1] (shd c τ e ((0 : ℝ) + u * I))) (𝓝[>] 0)
      (𝓝 (cu c (n (N + 1)) (y (N + 1)) i)) :=
  by
  have h3 : Tendsto (Rb c τ) (𝓝[>] 0) (𝓝 (y (N + 1))) := d.land C
  have h4 := ((Pseudo.f_iter_diff c (kap (n N) i j - 1)).continuous.tendsto _).comp h3
  rw [iter_α_at C h1 j] at h4
  exact h4.congr fun u => by simp [shd]

omit hq d [NeZero q] in
lemma shi_cont (k : ℕ) {w H : ℝ} :
    ContinuousOn (fun z => (f c)^[k] (shd c τ e z)) (Kr w H) :=
  (Pseudo.f_iter_diff c _).continuous.comp_continuousOn
    ((slt₁ C).X.cont.comp (f := fun z : ℂ => (τ + e * z.re, z.im)) (by fun_prop) fun z hz =>
      ⟨mem_univ _, hz.2.1⟩)

theorem shi_w (h1 : 1 ≤ i) (h2 : i ≤ n N) (j : ZMod q) {z : ℂ}
    (hz : z ∈ Kr (w₁ n N t t') (H₁ n N)) :
    (f c)^[kap (n N) i j - 1] (shd c τ e z) ∈ WDi c n N t y i j :=
  by
  set g : ℂ → ℂ := fun z => (f c)^[kap (n N) i j - 1] (shd c τ e z)
  have h3 : IsPreconnected (g '' Kr (w₁ n N t t') (H₁ n N)) :=
    (kr_convex _ _).isPreconnected.image _ (shi_cont C _)
  have h4 : cu c (n (N + 1)) (y (N + 1)) i ∈ closure (g '' Kr (w₁ n N t t') (H₁ n N)) :=
    mem_closure_of_tendsto (shi_base C d h1 j)
      ((kr_ev ⟨le_rfl, w₁_pos C⟩ (H₁_pos (n := n) (N := N))).mono fun u hu => ⟨_, hu, rfl⟩)
  have h5 := h3.subset_closure (subset_insert _ _) (insert_subset h4 subset_closure)
  refine h5.subset_connectedComponentIn (mem_insert _ _) ?_ (Or.inr ⟨z, hz, rfl⟩)
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact qi_off C hq (αi_qp C _)
  · exact (shi_off C hq d h1 h2 j hz.1 hz.2).2

/-! ## The sheets in the disk of the bush -/

variable {K : ℝ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a : ℂ} {ι ee : ℂ → ℂ}
  (B :
    Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX
      h P h₀ P₀ u v a ι ee)
include B

/-- **the sheets end in the strips**: `L` = any lift of the sheet of the hole `j`, from the base
point -/
theorem sheet_ends_at (h1 : 1 ≤ i) (h2 : i ≤ n N) (j : ZMod q) {L : ℂ → ℂ} (L1 : ContinuousOn L
    (Kr (w₁ n N t t') (H₁ n N))) (L2 : ∀ z ∈ Kr (w₁ n N t t') (H₁ n N), ‖L z‖ < 1 ∧ σ (u (L z)) =
    (f c)^[kap (n N) i j - 1] (shd c τ e z))
    (L3 : Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : x ∈ Ico 0 (w₁ n
        N t t')) (hl : Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2)))) {A : ℂ → ℂ}
    (hA : CL (Ytr c (n N) (n (N + 1)) (n (N + 2)) i X' σ) (Qtr c (n N) (n (N + 1)) i X' σ)
        h P u j A) : ∀ ε > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, L (x + s * I) ∈ A '' (S (h j) ∩ {z | z.im < ε})
        := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp := B.wd.bd.univ
  have O := oi_nd C (i := i)
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := Fl.lift_disk B.fill O.opn O.conn O.bdd O.hull (xi_sub_o C)
      oi_sub_om (oi_lit C)
  have sX : ∀ x ∈ X', σ x ∈ Bsh c (n N) (n (N + 1)) i := fun x hx => B.fill.img ▸ mem_image_of_mem
      σ hx
  have hb : ∀ x ∈ X', g (σ x) = x := fun x hx => B.inj (Or.inl (g5 (sX x hx))) (Or.inl hx)
      (g4 _ (xi_sub_o C (sX x hx)))
  have gz : g (cu c (n (N + 1)) (y (N + 1)) i) = 0 := by have := hb 0 B.wd.zero; rwa [B.cusp]
      at this
  have wo := wi_sub_o (c := c) (n := n) (N := N) (t := t) (y := y) (i := i) j
  have gc : ∀ x ∈ ODi c n N t y i, ContinuousAt g x := fun x hx => g1.continuousOn.continuousAt
      (O.opn.mem_nhds hx)
  have vY : cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) ∈ Yp c (n N) (n (N + 1)) (n (N + 2))
      i j := cu_mem C _
  have vX : cu c (n (N + 2)) (y (N + 2)) (kap (n N) i j) ∈ Bsh c (n N) (n (N + 1)) i :=
      qp_sub (N := N + 1) C (by omega) (i := i) _ (yp_sub (N := N + 1) C (by omega) (i := i) _ vY)
  set sh : ℂ → ℂ := fun z => (f c)^[kap (n N) i j - 1] (shd c τ e z) with hsh
  have shw : ∀ z ∈ Kr (w₁ n N t t') (H₁ n N), sh z ∈ WDi c n N t y i j := fun z hz => shi_w C hq d
      h1 h2 j hz
  have W := wi_nd C hq (i := i) j
  -- the disk `g '' W`
  have nd : Nd (g '' WDi c n N t y i j) := by
    have gm : g '' WDi c n N t y i j ⊆ ball 0 1 := image_subset_iff.2 fun x hx => g2 (wo hx)
    obtain ⟨-, k1, -⟩ := Fl.exists_inv W.opn (g1.mono wo) (g3.mono wo)
    exact ⟨k1, W.conn.image _ (g1.continuousOn.mono wo), isBounded_ball.subset gm,
        MLC.Lev.sc_img W.sc (g1.continuousOn.mono wo) (B.fill.holo.continuousOn.mono gm)
        fun z hz => g4 z (wo hz)⟩
  have petal : Qtr c (n N) (n (N + 1)) i X' σ j ⊆ g '' WDi c n N t y i j := fun x hx => ⟨σ x,
      qi_sub_w C hq _ hx.2, hb x hx.1⟩
  have uo : g '' WDi c n N t y i j ⊆ Uo (Ytr c (n N) (n (N + 1)) (n (N + 2)) i X' σ) j := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨g2 (wo hx), fun h => ?_⟩
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
    have h2 : σ (g x) ∈ Yp c (n N) (n (N + 1)) (n (N + 2)) i l := hl'.2
    rw [g4 _ (wo hx)] at h2
    exact disjoint_left.1 (wi_yp hl) hx h2
  -- `u ∘ L` is the lift of the sheet by `g`
  have gsc : ContinuousOn (fun z => g (sh z)) (Kr (w₁ n N t t') (H₁ n N)) := g1.continuousOn.comp
      (shi_cont C _) fun z hz => wo (shw z hz)
  have lb : MapsTo L (Kr (w₁ n N t t') (H₁ n N)) (ball 0 1) := fun z hz => mem_ball1.2 (L2 z hz).1
  have ub : MapsTo u (ball 0 1) (ball 0 1) := fun x hx => (hp.maps hx).1
  have t1 : Tendsto (fun s : ℝ => u (L ((0 : ℝ) + s * I))) (𝓝[>] 0) (𝓝 0) := by
    have := (hp.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds b0)).tendsto.comp L3
    rwa [B.wd.base] at this
  have t2 : Tendsto (fun s : ℝ => g (sh ((0 : ℝ) + s * I))) (𝓝[>] 0) (𝓝 0) := by
    have := (gc _ (xi_sub_o C (αi_mem C))).tendsto.comp (shi_base C d h1 j)
    rwa [gz] at this
  have key : ∀ z ∈ Kr (w₁ n N t t') (H₁ n N), u (L z) = g (sh z) := lift_uq (kr_convex _
      _).isPreconnected (hp.diff.continuousOn.comp L1 lb) gsc
    (fun z hz => inj_of_deriv B.fill.holo (mem_ball1.1 (ub (lb hz))) (B.fill.imm _ (ub (lb hz))))
        (fun z hz => by rw [(L2 z hz).2, g4 _ (wo (shw z hz))])
    (inj_of_deriv B.fill.holo (x := 0) (by simp) (B.fill.imm 0 b0)) (kr_ev ⟨le_rfl, w₁_pos C⟩
        (H₁_pos (n := n) (N := N))) t1 t2
  have hS : Shl u (fun z => g (sh z)) (w₁ n N t t') (H₁ n N) L := ⟨L1, fun z hz => (L2 z hz).1,
      key, L3⟩
  refine Shl.ends B.wd B.ptl H₁_pos hS hA nd petal uo (fun z hz => ⟨_, shw z hz, rfl⟩)
      hx fun O' o1 o2 => ?_
  have h4 := ((Pseudo.f_iter_diff c (kap (n N) i j - 1)).continuous.tendsto _).comp hl
  rw [iter_v_at C h1 j] at h4
  have h5 : Tendsto (fun s : ℝ => sh (x + s * I)) (𝓝[>] 0) (𝓝 (cu c (n (N + 2)) (y (N + 2))
      (kap (n N) i j))) := h4.congr fun s => by simp [sh, shd]
  refine ((gc _ (xi_sub_o C vX)).tendsto.comp h5).eventually (o1.mem_nhds (o2 ⟨g5 vX, ?_⟩))
  rw [mem_preimage, g4 _ (xi_sub_o C vX)]; exact vY

end chain

end MLC.Bus
