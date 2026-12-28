/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvM
public import LeanPool.MandelbrotLocalConnectivity.RgI

/-!
# Waves, IV: the obstacles

Package W4, C2 (`notes-review/W4-blueprint.md`). `Ob k j` = the points of the band of the place
`j` that `f^{(j+1) n N}` maps into the little set `K k`: for `k = N + 1` a preimage of a petal of
the next level, for `k = N + 2` one petal in it.

* **`obst`**: `f^i (Ob k j)` is a full continuum in the petal `f^i (K N)`, mapped onto `f^i (K
  k)`; it is after the place `j` and before the place `j + 1`; the flower is before the place 1;
  obstacles that are not neighbours are disjoint.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-! ## 1. Little sets -/

/-- one can go from `z` to the basin of infinity without meeting `A` -/
def Esc (c : ℂ) (A : Set ℂ) (z : ℂ) : Prop :=
  ∃ C, IsPreconnected C ∧ z ∈ C ∧ Disjoint C A ∧ ∃ w ∈ C, w ∉ fill c

/-- off the closure of a component of the complement of a set of rays -/
lemma esc_comp {c z a : ℂ} {E : Set ℂ} (hc : c ∈ M) (hE : Rs c E)
    (hz : z ∉ closure (connectedComponentIn Eᶜ a)) :
    Esc c (closure (connectedComponentIn Eᶜ a)) z :=
  by
  obtain ⟨r, hr, hb⟩ :=
    Metric.isOpen_iff.1 (isClosed_closure (s := connectedComponentIn Eᶜ a)).isOpen_compl z
      hz
  obtain ⟨w, hw, hwE⟩ :=
    (hE.dense hc).inter_open_nonempty (ball z r) isOpen_ball ⟨z, mem_ball_self hr⟩
  obtain ⟨θ, -, hθ⟩ := hE.has hc hwE
  have hwW := mem_connectedComponentIn (F := Eᶜ) hwE
  refine
    ⟨ball z r ∪ connectedComponentIn Eᶜ w,
      (convex_ball z r).isPreconnected.union w hw hwW isPreconnected_connectedComponentIn,
      Or.inl (mem_ball_self hr), ?_, _, Or.inr (hθ 1 one_pos), (dynM hc).esc θ 1 one_pos⟩
  refine
    Disjoint.union_left (disjoint_left.2 hb)
      (Disjoint.closure_right (disjoint_left.2 fun u hu hu' => ?_)
        hE.closed.isOpen_compl.connectedComponentIn)
  exact
    hb hw
      (subset_closure
        (by rw [connectedComponentIn_eq hu', ← connectedComponentIn_eq hu]; exact hwW))

/-- the same for a preimage -/
lemma esc_pre {c z a : ℂ} {E : Set ℂ} (hc : c ∈ M) (hE : Rs c E) (m : ℕ)
    (hz : (f c)^[m] z ∉ closure (connectedComponentIn Eᶜ a)) :
    Esc c ((f c)^[m] ⁻¹' closure (connectedComponentIn Eᶜ a)) z :=
  by
  have hfc := (Pseudo.f_iter_diff c m).continuous
  obtain ⟨r, hr, hb⟩ :=
    Metric.isOpen_iff.1
      ((isClosed_closure (s := connectedComponentIn Eᶜ a)).preimage hfc).isOpen_compl z hz
  obtain ⟨w, hw, hwE⟩ :=
    ((hE.pre hc m).dense hc).inter_open_nonempty (ball z r) isOpen_ball
      ⟨z, mem_ball_self hr⟩
  obtain ⟨θ, -, hθ⟩ := (hE.pre hc m).has hc hwE
  have hwW := mem_connectedComponentIn (F := ((f c)^[m] ⁻¹' E)ᶜ) hwE
  have hwW' := mem_connectedComponentIn (F := Eᶜ) (x := (f c)^[m] w) hwE
  refine
    ⟨ball z r ∪ connectedComponentIn ((f c)^[m] ⁻¹' E)ᶜ w,
      (convex_ball z r).isPreconnected.union w hw hwW isPreconnected_connectedComponentIn,
      Or.inl (mem_ball_self hr), ?_, _, Or.inr (hθ 1 one_pos), (dynM hc).esc θ 1 one_pos⟩
  refine Disjoint.union_left (disjoint_left.2 hb) (disjoint_left.2 fun u hu hu' => ?_)
  have h1 : (f c)^[m] u ∈ connectedComponentIn Eᶜ ((f c)^[m] w) :=
    (isPreconnected_connectedComponentIn.image _ hfc.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hwW) (by
      rintro _ ⟨u', h', rfl⟩;
        exact (connectedComponentIn_subset _ _ h' : u' ∈ ((f c)^[m] ⁻¹' E)ᶜ))
      (mem_image_of_mem _ hu)
  obtain ⟨p, hp, hp'⟩ :=
    mem_closure_iff.1 hu' _ hE.closed.isOpen_compl.connectedComponentIn h1
  exact
    hb hw
      (subset_closure
        (by rw [connectedComponentIn_eq hp', ← connectedComponentIn_eq hp]; exact hwW'))

lemma Esc.mono {c z : ℂ} {A B : Set ℂ} (h : Esc c B z) (hA : A ⊆ B) : Esc c A z := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h; exact ⟨C, h1, h2, h3.mono_right hA, h4⟩

/-- a set is full if one can go from each point of the complement to the basin -/
lemma full_of_esc {c : ℂ} {A : Set ℂ} (hc : c ∈ M) (hA : A ⊆ fill c)
    (h : ∀ z ∉ A, Esc c A z) : IsPreconnected Aᶜ :=
  by
  have hb : IsPreconnected (fill c)ᶜ :=
    by
    have e : (fill c)ᶜ = (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (univ ×ˢ Ioi 0) :=
      by
      ext z; constructor
      · intro hz; obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc hz;
        exact ⟨(θ, u), ⟨mem_univ _, hu⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact (dynM hc).esc _ _ hq.2
    rw [e]; exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ (dynM hc).cont
  refine isPreconnected_of_forall (Rb c 0 1) fun z hz => ?_
  obtain ⟨C, h1, h2, h3, w, h4, h5⟩ := h z hz
  exact
    ⟨C ∪ (fill c)ᶜ,
      union_subset (fun u hu hu' => disjoint_left.1 h3 hu hu') (compl_subset_compl.2 hA),
      Or.inr ((dynM hc).esc 0 1 one_pos), Or.inl h2, h1.union w h4 h5 hb⟩

/-- a compact set with a connected injective image is connected -/
lemma conn_of_image {g : ℂ → ℂ} {A : Set ℂ} (hA : IsCompact A) (hg : ContinuousOn g A)
    (hi : InjOn g A) (h : IsConnected (g '' A)) : IsConnected A :=
  by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have h2 : IsClosedEmbedding (A.domRestrict g) :=
    hg.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)
  have h3 : IsPreconnected (A.domRestrict g '' univ) := by
    rw [image_univ, range_domRestrict]; exact h.isPreconnected
  refine ⟨h.nonempty.of_image, ?_⟩
  have h4 :=
    (h2.isInducing.isPreconnected_image.1 h3).image _ continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at h4

section
variable {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

lemma K_cpt (L : Lv c n t t' y y' K) : IsCompact K :=
  by
  have hF : IsCompact (fill c) := Tn.fill_compact L.hc
  have e : K = fill c ∩ ⋂ k : ℕ, ((f c)^[n])^[k] ⁻¹' closure (Sec' (Rb c) n y y' t t') := by
    rw [L.kf]; ext z; simp
  rw [e]
  exact
    hF.inter_right
      (isClosed_iInter fun k =>
        isClosed_closure.preimage ((Pseudo.f_iter_diff c n).continuous.iterate k))

/-- **From a point that is not mapped into the little set one can go to the basin.** -/
theorem K_esc (L : Lv c n t t' y y' K) (m : ℕ) {z : ℂ} (hz : (f c)^[m] z ∉ K) :
    Esc c ((f c)^[m] ⁻¹' K) z := by
  have hc := L.hc
  by_cases hf : z ∈ fill c
  swap
  · exact ⟨{ z }, isPreconnected_singleton, rfl, disjoint_singleton_left.2 hz, z, rfl, hf⟩
  obtain ⟨k, hk⟩ :
    ∃ k : ℕ, ((f c)^[n])^[k] ((f c)^[m] z) ∉ closure (Sec' (Rb c) n y y' t t') := by
    by_contra! h; exact hz (by rw [L.kf]; exact ⟨L.dyn.mem_iter hf m, h⟩)
  have e : ∀ w, ((f c)^[n])^[k] ((f c)^[m] w) = (f c)^[n * k + m] w := fun w => by
    rw [← Function.iterate_mul, iter_add]
  rw [e] at hk
  have hy' := L.A.land_K L.A.l₃
  have hE : Rs c (R4 c n t t' y y') :=
    ((Rs.ray hc L.A.C.mem L.A.C.land).union (Rs.ray hc L.A.C.mem L.A.C.land')).union
      ((Rs.ray hc hy' L.A.l₃).union (Rs.ray hc hy' L.A.l₄))
  refine (esc_pre hc hE _ hk).mono fun w hw => ?_
  rw [mem_preimage, L.kf] at hw
  rw [mem_preimage, ← e]; exact hw.2 k
end

/-! ## 2. The obstacles in the strip -/

/-- the obstacle of the little set `K'` at the place `j` -/
def Obs (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (K' : Set ℂ) (j : ℕ) : Set ℂ :=
  Bn c P t t' s s' x j ∩ (f c)^[(j + 1) * P] ⁻¹' K'
/-- before the place `j`, in the petal `i` -/
def Gi (c : ℂ) (P : ℕ) (t t' s s' : ℝ) (x : ℕ → ℂ) (i j : ℕ) : Set ℂ :=
  Sec (Rb c) ((f c)^[i] (x j)) (2 ^ i * hh t (P * (j + 1)) s')
    (2 ^ i * hh t' (P * (j + 1)) s -
      ⌊2 ^ i * hh t' (P * (j + 1)) s - 2 ^ i * hh t (P * (j + 1)) s'⌋)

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
local notation "GI" => Gi c P t t' s s' x

/-- from the points off a band one can go to the basin -/
lemma B_esc (j : ℕ) {z : ℂ} (hz : z ∉ BB j) : Esc c (BB j) z :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have o := H.ord j
  by_cases h : z ∈ GG j
  · exact
      ⟨GG j, isPreconnected_connectedComponentIn, h,
        disjoint_left.2 fun w hw hw' => hw'.2 hw, _,
        H.dy.mem_sec (H.xf j) o.2.1
          (by linarith [(H.l_io j H.hs').1.1, (H.l_io j H.hs).2.2]) (θ :=
          (hh t (P * (j + 1)) s' + hh t' (P * (j + 1)) s) / 2)
          ⟨by linarith [o.2.1], by linarith [o.2.1]⟩ one_pos,
        H.dy.esc _ 1 one_pos⟩
  · exact
      (esc_comp H.hc
            ((Rs.ray H.hc (H.xf _) (H.out j).1).union (Rs.ray H.hc (H.xf _) (H.out j).2))
            fun h' => hz ⟨h', h⟩).mono
        sdiff_subset

lemma K₂V : K₂ ⊆ closure (Sec (Rb c) v s s') := fun _ hz => closure_mono H.L₂.sub (K_clos H.L₂ hz)
lemma K₂K : K₂ ⊆ K := (H.L.K_sub H.L₂ H.h).1
lemma K₂S : K₂ ⊆ S' := (H.L.K_sub H.L₂ H.h).2

/--
**The obstacles are full continua, in the petal, and are mapped onto each other.** `K'` is a
little set in `K₂`.
-/
theorem obs {n' : ℕ} {τ τ' : ℝ} {w w' : ℂ} {K' : Set ℂ} (L' : Lv c n' τ τ' w w' K')
    (hK : K' ⊆ K₂) (j : ℕ) :
    IsCompact (Obs c P t t' s s' x K' j) ∧
      IsConnected (Obs c P t t' s s' x K' j) ∧
        IsPreconnected (Obs c P t t' s s' x K' j)ᶜ ∧
          Obs c P t t' s s' x K' j ⊆ K ∧
            (f c)^[(j + 1) * P] '' Obs c P t t' s s' x K' j = K' :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  have hco : ∀ k, Continuous (f c)^[k] := fun k => (Pseudo.f_iter_diff c k).continuous
  have hcpt : ∀ j, IsCompact (Obs c P t t' s s' x K' j) := fun j =>
    ((Pb.proper_iter c _).isCompact_preimage (K_cpt L')).inter_left (H.cl_B j)
  have key :
    IsConnected (Obs c P t t' s s' x K' j) ∧
      Obs c P t t' s s' x K' j ⊆ K ∧ (f c)^[(j + 1) * P] '' Obs c P t t' s s' x K' j = K' :=
    by
    induction j with
    | zero =>
      -- `f^{P-1}` maps the obstacle bijectively onto `f⁻¹(K')`
      have e1 : (f c)^[P - 1] '' Obs c P t t' s s' x K' 0 = f c ⁻¹' K' :=
        by
        refine Subset.antisymm ?_ fun u hu => ?_
        · rintro _ ⟨z, hz, rfl⟩
          have := hz.2;
          rw [zero_add, one_mul, mem_preimage, ← Pb.Ctx.f_pred H.L.hn] at this; exact this
        · obtain ⟨z, hz, rfl⟩ :=
            X.sec_surj (H.L.sub (H.K₂S (hK hu)) : f c u ∈ Sec (Rb c) y t t')
          rw [mem_preimage, Pb.Ctx.f_pred H.L.hn] at hu
          exact ⟨z, ⟨H.B_zero_of hz (H.K₂V (hK hu)), by rwa [zero_add, one_mul]⟩, rfl⟩
      refine
        ⟨conn_of_image (hcpt 0) (hco _).continuousOn (X.sec_inj.mono fun z hz => H.B_sub 0 hz.1) (by
              rw [e1]
              exact ⟨⟨0, by simpa [f] using L'.I.cmem⟩, pre_conn L'.I.conn L'.I.cmem⟩),
          fun z hz => ?_, ?_⟩
      · have := hz.2; rw [zero_add, one_mul] at this
        exact K_back H.L (subset_closure (H.B_sub 0 hz.1)) (H.K₂K (hK this))
      · have e2 : (f c)^[(0 + 1) * P] = f c ∘ (f c)^[P - 1] := by
          funext z
          rw [zero_add, one_mul]
          exact (Pb.Ctx.f_pred H.L.hn z).symm
        rw [e2, image_comp, e1]; exact image_preimage_eq _ f_surj
    | succ j
      ih =>
      have e1 : (f c)^[P] '' Obs c P t t' s s' x K' (j + 1) = Obs c P t t' s s' x K' j :=
        by
        have e : ∀ z, (f c)^[(j + 1) * P] ((f c)^[P] z) = (f c)^[(j + 1 + 1) * P] z :=
          fun z => by rw [iter_add]; congr 2; ring
        refine Subset.antisymm ?_ fun u hu => ?_
        · rintro _ ⟨z, hz, rfl⟩;
          exact ⟨H.B_maps j hz.1, by rw [mem_preimage, e]; exact hz.2⟩
        · obtain ⟨z, hz, rfl⟩ := H.B_surj j hu.1;
          exact ⟨z, ⟨hz, by rw [mem_preimage, ← e]; exact hu.2⟩, rfl⟩
      refine
        ⟨conn_of_image (hcpt _) (hco _).continuousOn ((H.B_inj j).mono inter_subset_left)
            (by rw [e1]; exact ih.1),
          fun z hz => ?_, ?_⟩
      · exact
          K_back H.L (subset_closure (H.B_sub _ hz.1)) (ih.2.1 (e1 ▸ mem_image_of_mem _ hz))
      · rw [show (j + 1 + 1) * P = (j + 1) * P + P by ring, Function.iterate_add,
          image_comp, e1];
        exact ih.2.2
  refine ⟨hcpt j, key.1, full_of_esc H.hc (key.2.1.trans H.L.I.sub) fun z hz => ?_, key.2⟩
  by_cases h : z ∈ BB j
  · exact (K_esc L' _ fun h' => hz ⟨h, h'⟩).mono inter_subset_right
  · exact (H.B_esc j h).mono inter_subset_left

/-! ## 3. The petal `i` -/

/-- the angles of the petal `i` -/
lemma gi_ang {i : ℕ} (hi : i < P) (j : ℕ) :
    ∃ κ : ℤ,
      ⌊2 ^ i * hh t' (P * (j + 1)) s - 2 ^ i * hh t (P * (j + 1)) s'⌋ = κ ∧
        κ = ⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋ ∧
          2 ^ i * t' - κ < 2 ^ i * t + 1 ∧
            2 ^ i * (t + (t' - t) / 2 ^ P) ≤ 2 ^ i * (t' - (t' - t) / 2 ^ P) - κ ∧
              2 ^ i * t < 2 ^ i * hh t (P * (j + 1)) s' ∧
                2 ^ i * hh t (P * (j + 1)) s' < 2 ^ i * (t + (t' - t) / 2 ^ P) ∧
                  2 ^ i * (t' - (t' - t) / 2 ^ P) < 2 ^ i * hh t' (P * (j + 1)) s ∧
                    2 ^ i * hh t' (P * (j + 1)) s < 2 ^ i * t' :=
  by
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨l1, l2⟩ := (H.lr j H.hs').1; obtain ⟨r1, r2⟩ := (H.lr j H.hs).2
  have g1 := H.L.two_le_gp hi
  have g2 : gp t t' i < 1 := Lv.gp_lt i
  have m1 := mul_lt_mul_of_pos_left l1 q; have m2 := mul_lt_mul_of_pos_left l2 q;
  have m3 := mul_lt_mul_of_pos_left r1 q; have m4 := mul_lt_mul_of_pos_left r2 q
  have e : gp t t' i = 2 ^ i * t' - 2 ^ i * t - ⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋ := rfl
  have e1 : (2 : ℝ) ^ i * (t + (t' - t) / 2 ^ P) = 2 ^ i * t + 2 ^ i * ((t' - t) / 2 ^ P) :=
    by ring
  have e2 :
    (2 : ℝ) ^ i * (t' - (t' - t) / 2 ^ P) = 2 ^ i * t' - 2 ^ i * ((t' - t) / 2 ^ P) := by
    ring
  refine
      ⟨⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋, Int.floor_eq_iff.2 ⟨?_, ?_⟩, rfl, ?_, ?_, m1, m2, m3,
        m4⟩ <;>
    linarith

/-- the rays at `f^i (x j)` -/
lemma gi_ld (i j : ℕ) :
    (f c)^[i] (x j) ∈ fill c ∧
      Ld (Rb c) (2 ^ i * hh t (P * (j + 1)) s') ((f c)^[i] (x j)) ∧
        Ld (Rb c)
          (2 ^ i * hh t' (P * (j + 1)) s -
            ⌊2 ^ i * hh t' (P * (j + 1)) s - 2 ^ i * hh t (P * (j + 1)) s'⌋)
          ((f c)^[i] (x j)) :=
  by
  refine ⟨H.dy.mem_iter (H.xf j) i, H.dy.ld_iter (H.inn j).1 i, ?_⟩
  have :=
    H.dy.ld_add (-⌊2 ^ i * hh t' (P * (j + 1)) s - 2 ^ i * hh t (P * (j + 1)) s'⌋)
      (H.dy.ld_iter (H.inn j).2 i)
  rwa [Int.cast_neg, ← sub_eq_add_neg] at this

/-- **what is before the place `j` in the strip is before the place `j` in the petal `i`**
-/
lemma gi_iff {i : ℕ} (hi : i < P) (j : ℕ) :
    ∃ E, Rs c E ∧ ∀ z ∈ S', z ∉ E → (z ∈ GG j ↔ (f c)^[i] z ∈ GI i j) :=
  by
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨κ, k0, -, k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi j
  obtain ⟨h0, h1, h2⟩ := H.gi_ld i j
  have hE :=
    (H.rs4.union (H.rsJ j)).union
      (((Rs.ray H.hc h0 h1).union (Rs.ray H.hc h0 h2)).pre H.hc i)
  refine ⟨_, hE, fun z hz hzE => ?_⟩
  obtain ⟨θ, hθ⟩ := hE.has H.hc hzE
  obtain ⟨u, hu, h⟩ := H.rep hθ (subset_union_left.trans subset_union_left) hz
  have k := hh_in H.L hu
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have ll := (H.lr j H.hs').1.2; have rr := (H.lr j H.hs).2.1
  rw [Gi]
  rw [k0] at h2 ⊢
  have mi : ∀ {a b : ℝ}, 2 ^ i * a < 2 ^ i * b ↔ a < b := fun {a b} =>
    mul_lt_mul_iff_right₀ q
  have key :
    ∀ θ,
      Has c
          (R₄ ∪ RR j ∪
            (f c)^[i] ⁻¹'
              (ry (Rb c) ((f c)^[i] (x j)) (2 ^ i * hh t (P * (j + 1)) s') ∪
                ry (Rb c) ((f c)^[i] (x j))
                  (2 ^ i * hh t' (P * (j + 1)) s -
                    ⌊2 ^ i * hh t' (P * (j + 1)) s - 2 ^ i * hh t (P * (j + 1)) s'⌋)))
          z θ →
        ((f c)^[i] z ∈
            Sec (Rb c) ((f c)^[i] (x j)) (2 ^ i * hh t (P * (j + 1)) s')
              (2 ^ i * hh t' (P * (j + 1)) s - κ) ↔
          ∃ k : ℤ,
            2 ^ i * θ + k ∈
              Ioo (2 ^ i * hh t (P * (j + 1)) s') (2 ^ i * hh t' (P * (j + 1)) s - κ)) :=
    fun θ hθ =>
    ((hθ.mono subset_union_right).iter H.hc).sec H.hc h0 (by linarith) (by linarith) h1 h2
      (by rw [k0])
  rcases h with h | h
  · rw [key _ h, H.G_iff j h (H.a_io hu).1 (subset_union_right.trans subset_union_left)]
    have m1 := mi.2 k.1.1; have m2 := mi.2 k.1.2
    constructor
    · rintro ⟨g1, -⟩; exact ⟨0, by have := mi.2 g1; push_cast; constructor <;> linarith⟩
    · rintro ⟨k', g1, g2⟩
      refine ⟨mi.1 (lt_of_not_ge fun g3 => ?_), by linarith [k.1.2]⟩
      have g4 : (0 : ℝ) < k' := by linarith
      have g5 : (k' : ℝ) < 1 := by linarith
      have g4 : 0 < k' := by exact_mod_cast g4
      have g5 : k' < 1 := by exact_mod_cast g5
      omega
  · rw [key _ h, H.G_iff j h (H.a_io hu).2 (subset_union_right.trans subset_union_left)]
    have m1 := mi.2 k.2.1; have m2 := mi.2 k.2.2
    constructor
    · rintro ⟨-, g1⟩; exact ⟨-κ, by have := mi.2 g1; push_cast; constructor <;> linarith⟩
    · rintro ⟨k', g1, g2⟩
      refine ⟨by linarith [k.2.1], mi.1 (lt_of_not_ge fun g3 => ?_)⟩
      have g4 : (-1 : ℝ) < k' + κ := by linarith
      have g5 : (k' : ℝ) + κ < 0 := by linarith
      have g4 : (-1 : ℤ) < k' + κ := by exact_mod_cast g4
      have g5 : k' + κ < (0 : ℤ) := by exact_mod_cast g5
      omega

lemma op_Gi (i j : ℕ) : IsOpen (GI i j) := by
  obtain ⟨h0, h1, h2⟩ := H.gi_ld i j
  exact ((H.dy.ry_closed h1).union (H.dy.ry_closed h2)).isOpen_compl.connectedComponentIn

lemma gi_in {i : ℕ} (hi : i < P) (j : ℕ) :
    MapsTo (f c)^[i] (closure (GG j ∩ S')) (closure (GI i j)) :=
  by
  obtain ⟨E, hE, h⟩ := H.gi_iff hi j
  have h1 : MapsTo (f c)^[i] ((GG j ∩ S') ∩ Eᶜ) (GI i j) := fun z hz =>
    (h z hz.1.2 hz.2).1 hz.1.1
  exact fun z hz =>
    h1.closure (Pseudo.f_iter_diff c i).continuous
      (closure_minimal ((hE.dense H.hc).open_subset_closure_inter ((H.op_G j).inter H.op_S))
        isClosed_closure hz)

lemma gi_not {i : ℕ} (hi : i < P) (j : ℕ) {z : ℂ} (hz : z ∈ BB j) : (f c)^[i] z ∉ GI i j :=
  by
  obtain ⟨E, hE, h⟩ := H.gi_iff hi j
  have h1 : MapsTo (f c)^[i] (BB j ∩ Eᶜ) (GI i j)ᶜ := fun z hz hz' =>
    hz.1.2 ((h z (H.B_sub j hz.1) hz.2).2 hz')
  have h2 := h1.closure (Pseudo.f_iter_diff c i).continuous (H.B_dense j hE hz)
  rwa [(H.op_Gi i j).isClosed_compl.closure_eq] at h2

lemma gi_mono {i : ℕ} (hi : i < P) (j : ℕ) : GI i j ⊆ GI i (j + 1) := by
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨κ, k0, k0', k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi j
  obtain ⟨κ', l0, l0', l1, l2, l3, l4, l5, l6⟩ := H.gi_ang hi (j + 1)
  obtain rfl : κ' = κ := l0'.trans k0'.symm
  obtain ⟨h0, h1, h2⟩ := H.gi_ld i j
  obtain ⟨h0', h1', h2'⟩ := H.gi_ld i (j + 1)
  have o := H.ord j; have o' := H.ord' j
  have m1 := mul_le_mul_of_nonneg_left (o'.1.trans o.1.le) q.le
  have m2 := mul_le_mul_of_nonneg_left (o.2.2.le.trans o'.2) q.le
  unfold Gi
  rw [k0] at h2 ⊢; rw [l0] at h2' ⊢
  exact sec_grow H.dy Tn.hyps.jan h0 h0' m1 (by linarith) (by linarith) (by linarith) h1 h2 h1' h2'

/-- the band is before the next place -/
lemma B_cl (j : ℕ) : BB j ⊆ closure (GG (j + 1) ∩ S') := fun z hz => by
  have h1 := H.op_S.inter_closure (t := OO j) ⟨H.B_sub j hz, hz.1⟩
  rw [inter_comm] at h1
  exact closure_mono (inter_subset_inter_left _ (H.O_G j)) h1

/-- **The flower is before the place 1.** -/
theorem flower {i l q : ℕ} (hi : i < P) (hq : m = P * q) (hl : l < q) : (f c)^[i + l * P]
    '' K₂ ⊆ closure (GI i 1) := by
  obtain ⟨Φ, b, ε, N, X₂⟩ := H.L₂.X
  have hc := H.hc
  rintro _ ⟨z₀, hz₀, rfl⟩
  rw [← iter_add]
  refine H.gi_in hi 1 ?_
  set A := (f c)^[l * P] '' K₂ with hA
  have hAv : v ∈ A := ⟨v, H.L₂.I.ymem, by
    rw [mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed H.hv l⟩
  have hAK : A ⊆ K := by
    rintro _ ⟨w, hw, rfl⟩; rw [mul_comm]; exact K_mul H.L (H.K₂K hw) l
  have hzA : (f c)^[l * P] z₀ ∈ A := mem_image_of_mem _ hz₀
  -- a point of the open outer sector
  have hO : ∀ z ∈ A, z ∈ OO 0 → z ∈ closure (GG 1 ∩ S') := fun z hz h => by
    have := (H.op_O 0).inter_closure ⟨h, K_clos H.L (hAK hz)⟩
    exact closure_mono (inter_subset_inter_left _ (H.O_G 0)) this
  by_cases hx : x 1 ∈ A
  · -- the petal with the critical point
    obtain ⟨a, ha, hax⟩ := hx
    have hle : ¬ l + 1 < q := fun h => by
      have hlt : l * P + P < m := by rw [hq]; nlinarith [Nat.mul_le_mul_left P (show l + 2 ≤ q by
          omega), H.L.hn]
      have e1 : (f c)^[P + l * P] a = v := by rw [← iter_add, hax, ← zero_add 1, H.step, H.zero]
      have e2 : (f c)^[P + l * P] v = v := by rw [show P + l * P =
        P * (l + 1) by ring, Function.iterate_mul]; exact Function.iterate_fixed H.hv _
      have e3 := X₂.inj_i (i := P + l * P) (by omega) (X₂.cl ha) (X₂.cl H.L₂.I.ymem)
          (e1.trans e2.symm)
      rw [e3, mul_comm, Function.iterate_mul, Function.iterate_fixed H.hv l, ← H.zero] at hax
      have := H.inj hax; omega
    have e : ∀ z ∈ A, (f c)^[P] z ∈ K₂ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [iter_add, show P + l * P = m by rw [hq, show q = l + 1 by omega]; ring]; exact
          H.L₂.I.maps hw
    refine H.B_cl 0 (H.B_zero_of ?_ (H.K₂V (e _ hzA)))
    have hyK : y ∉ K₂ := fun h => Lv.y_not (H.L.sub (H.K₂S h))
    refine TnI.sec'_of H.L.A (K_clos H.L (hAK hzA)) (H.L.I.sub (hAK hzA)) (fun h => hyK ?_)
        fun h => hyK ?_
    · have := e _ hzA; rwa [h, H.L.fix] at this
    · have := e _ hzA; rwa [h, H.L.map'] at this
  · -- the other petals do not meet the rays at `x 1`
    refine hO _ hzA ?_
    have hAc : IsPreconnected A := H.L₂.I.conn.image _ (Pseudo.f_iter_diff c
        _).continuous.continuousOn
    obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
    have o := H.ord 0
    have l1 := H.l_io 0 H.hs; have l2 := H.l_io 0 H.hs'
    have hw : hh t (P * (0 + 1)) s < hh t' (P * (0 + 1)) s' := (o.1.trans o.2.1).trans o.2.2
    have hv0 : v ∈ OO 0 := by
      refine (ry_sec hc (H.xf 1) H.vf (fun h => ?_) hw (by linarith [l1.1.1, l2.2.2])
        (H.out 0).1 (H.out 0).2 (by rw [← H.zero]; exact (H.inn 0).1) (Or.inl rfl)).2 ?_
      · rw [← H.zero] at h
        have := H.inj h
        omega
      · exact ⟨0, by simpa using ⟨by simpa using o.1, by simpa using o.2.1.trans o.2.2⟩⟩
    refine comp_sub (H.dy.avoid (H.xf 1) (by linarith [l1.1.1, l2.2.2]) (θ := (hh t (P * (0 + 1))
        s + hh t' (P * (0 + 1)) s') / 2) ⟨by linarith, by linarith⟩ one_pos) hAc (fun w hw h =>
        ?_) hAv hv0 hzA
    exact hx (by rcases h with h | h <;> rwa [H.dy.mem_K_ry (H.L.I.sub (hAK hw)) h] at hw)

/-- **obstacles that are not neighbours are disjoint** -/
theorem B_disj {j j' : ℕ} (h : j + 1 < j') : Disjoint (BB j) (BB j') :=
  disjoint_left.2 fun _ hz hz' =>
    hz'.2 (H.G_mono (Nat.succ_le_of_lt h) (H.cl_G (j + 1) (closure_mono (H.O_G j) hz.1)))

end Cx

/-! ## 4. The statement for a nest of levels -/

section levels
variable (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ) (x : ℕ → ℂ)

/--
the angles at the place `j` in the little set `f^i(K N)`; the second one is normalized, since
`f^i` need not be injective on the whole sector at `y N` (only on the strip)
-/
def e1 (i j : ℕ) : ℝ :=
  2 ^ i * hh (t N) (n N * (j + 1)) (t' (N + 1))
/-- The second angle of the sector after iteration, normalized relative to the first angle. -/
def e2 (i j : ℕ) : ℝ :=
  2 ^ i * hh (t' N) (n N * (j + 1)) (t (N + 1)) -
    ⌊2 ^ i * hh (t' N) (n N * (j + 1)) (t (N + 1)) -
        2 ^ i * hh (t N) (n N * (j + 1)) (t' (N + 1))⌋
/-- the sector at `f^i (x j)` that does not contain `f^i(α)`: what is before the place `j` -/
def Gs (i j : ℕ) : Set ℂ := Sec (Rb c) ((f c)^[i] (x j)) (e1 N n t t' i j) (e2 N n t t' i j)
/-- the strip of the petal `P_j` -/
def Stp (j : ℕ) : Set ℂ :=
  closure
      (Sec (Rb c) (x (j + 1)) (hh (t N) (n N * (j + 1)) (t (N + 1)))
        (hh (t' N) (n N * (j + 1)) (t' (N + 1)))) \
    Gs c N n t t' x 0 j
/--
the obstacle of level `k` at the place `j`: `k = N+1`: the petal `P_j`; `k = N+2`: ONE petal of
level `N+2` in `P_j`
-/
def Ob (k j : ℕ) : Set ℂ :=
  Stp c N n t t' x j ∩ (f c)^[(j + 1) * n N] ⁻¹' K k

/-- C2 -/
def Obst : Prop :=
  Nst c (N + 2) n t t' y y' K →
    1 ≤ N →
      Chn c N n t t' y K x →
        ∀ i < n N,
          ∀ k,
            k = N + 1 ∨ k = N + 2 →
              ∀ j,
                ∀ S,
                  S = (f c)^[i] '' Ob c N n t t' K x k j →
                    IsCompact S ∧
                      IsConnected S ∧
                        IsPreconnected Sᶜ ∧
                          S ⊆ (f c)^[i] '' K N ∧
                            (f c)^[(j + 1) * n N] '' S = (f c)^[i] '' K k ∧
                              InjOn (f c)^[i]
                                  (closure (Sec' (Rb c) (n N) (y N) (y' N) (t N) (t' N))) ∧
                                /- the order of the places -/
                                closure (Gs c N n t t' x i j) ⊆
                                    closure (Gs c N n t t' x i (j + 1)) ∧
                                  S ⊆ closure (Gs c N n t t' x i (j + 1)) ∧
                                    Disjoint S (Gs c N n t t' x i j) ∧
                                      /- the flower is before the place 1 -/
                                      (∀ l < n (N + 1) / n N,
                                          (f c)^[i + l * n N] '' K (N + 1) ⊆
                                            closure (Gs c N n t t' x i 1)) ∧
                                        ∀ j',
                                          j + 1 < j' →
                                            Disjoint S ((f c)^[i] '' Ob c N n t t' K x k j')

variable {c N n t t' y y' K x}

/-- a nest with a chain -/
lemma cx_of (S : Nst c (N + 2) n t t' y y' K) (hN : 1 ≤ N) (C : Chn c N n t t' y K x) :
    Cx c (y N) (y' N) (y (N + 1)) (y' (N + 1)) (n N) (n (N + 1)) (t N) (t' N) (t (N + 1))
      (t' (N + 1)) (K N) (K (N + 1)) x :=
  ⟨S.lv N hN (by omega), S.lv (N + 1) (by omega) (by omega), S.mono (by omega) (by omega),
    S.fix (by omega), C.zero, C.step, C.mem, C.inj, C.inn, C.out⟩

/-- the band and the obstacle in the two notations -/
lemma ob_eq
    (H :
      Cx c (y N) (y' N) (y (N + 1)) (y' (N + 1)) (n N) (n (N + 1)) (t N) (t' N) (t (N + 1))
        (t' (N + 1)) (K N) (K (N + 1)) x)
    (k j : ℕ) :
    Ob c N n t t' K x k j = Obs c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x (K k) j :=
  by
  have h0 : e2 N n t t' 0 j = hh (t' N) (n N * (j + 1)) (t (N + 1)) :=
    by
    obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
    have o := H.ord j
    rw [e2, pow_zero, one_mul, one_mul,
      Int.floor_eq_zero_iff.2
        ⟨by linarith, by linarith [(H.l_io j H.hs').1.1, (H.l_io j H.hs).2.2]⟩];
    simp
  have h1 : Gs c N n t t' x 0 j = G c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x j := by
    rw [Gs, h0, e1, pow_zero, one_mul, Function.iterate_zero]; rfl
  rw [Ob, Stp, h1]; rfl

/-- **The obstacles.** -/
theorem obst : Obst c N n t t' y y' K x := fun S hN C i hi k hk j T hT =>
  by
  have H := cx_of S hN C
  obtain ⟨Φ, b, ε, N₀, X⟩ := H.ctx
  have hL : ∃ n' τ τ' w w', Lv c n' τ τ' w w' (K k) ∧ K k ⊆ K (N + 1) :=
    by
    rcases hk with rfl | rfl
    · exact ⟨_, _, _, _, _, H.L₂, Subset.rfl⟩
    · exact
        ⟨_, _, _, _, _, S.lv (N + 2) (by omega) le_rfl,
          (H.L₂.K_sub (S.lv (N + 2) (by omega) le_rfl) (S.mono (by omega) le_rfl)).1⟩
  obtain ⟨n', τ, τ', w, w', L', hK⟩ := hL
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.obs L' hK j
  rw [ob_eq H] at hT
  have hco := (Pseudo.f_iter_diff c i).continuous
  have hinj := X.inj_i hi
  have hsub :
    ∀ j,
      Obs c (n N) (t N) (t' N) (t (N + 1)) (t' (N + 1)) x (K k) j ⊆
        closure (Sec' (Rb c) (n N) (y N) (y' N) (t N) (t' N)) :=
    fun j z hz => subset_closure (H.B_sub j hz.1)
  subst hT
  refine
    ⟨h1.image hco, h2.image _ hco.continuousOn,
      Tn.borsuk _ _ h1 h3 hco.continuousOn (hinj.mono (hsub j)), image_mono h4, ?_, hinj,
      closure_mono (H.gi_mono hi j), ?_, ?_, fun l hl => ?_, fun j' hj' => ?_⟩
  · rw [← image_comp, ← Function.iterate_add, Nat.add_comm, Function.iterate_add,
      image_comp, h5]
  · rintro _ ⟨z, hz, rfl⟩; exact H.gi_in hi (j + 1) (H.B_cl j hz.1)
  · exact disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact H.gi_not hi j hz.1)
  · exact H.flower hi (Nat.mul_div_cancel' (S.dvd N (by omega))).symm hl
  · rw [ob_eq H]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain rfl := hinj (hsub j' hz') (hsub j hz) e
    exact disjoint_left.1 (H.B_disj hj') hz.1 hz'.1
end levels

end MLC.Wv
