/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgB

/-! # Nested satellite levels, III: centers and cusps are separated

Paper proof: `notes-review/AL-proof.md`, 3.2, in angles. `y` is the base point of a level of
period `n`, `v` that of the next one, so `f^n(v) = v`; `p = f^i(y)`.
* `Lv.halves`: rays land at `v` in both arcs of the strip `0`;
* `Lv.sep_gap`: if all rays at `z` are in the gap `i` at `p`, and `z` is not in the strip `i` and
  not at its end, then the rays at `f^i(v)` separate `z` from `p`;
* `Lv.exists_gap`: for a satellite level every point `z ≠ p` is in one of these gaps;
* `Lv.sep_pt`: together;
* `Lv.sep_strips`: two points in different strips at `p` are separated by the rays at `p`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (An InA SepA)

variable {c y y' v v' z : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}

namespace Lv

/-- a sequence with `e (i+1) = 2^n e i` in `(0,1)` is impossible -/
lemma no_seq {n : ℕ} (hn : 0 < n) {e : ℕ → ℝ} (h0 : ∀ i, 0 < e i) (h1 : ∀ i, e i < 1)
    (h : ∀ i, e (i + 1) = 2 ^ n * e i) : False :=
  by
  have h2 : ∀ i, e i = (2 ^ n) ^ i * e 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [h, ih]; ring
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / e 0) h3
  have h4 := h1 i
  rw [div_lt_iff₀ (h0 0)] at hi
  rw [h2] at h4; linarith

lemma int_eq {a b : ℝ} {k : ℤ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (h : a = b + k) : a = b :=
  by
  have h1 : (-1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  have h1 : -1 < k := by exact_mod_cast h1
  have h2 : k < 1 := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simpa using h

/-- **rays in both halves of the strip** -/
theorem halves (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m)
    (hv : (f c)^[n] v = v) :
    (∃ x, 0 < x ∧ x < (t' - t) / 2 ^ n ∧ Ld (Rb c) (t + x) v) ∧
      ∃ x, 0 < x ∧ x < (t' - t) / 2 ^ n ∧ Ld (Rb c) (t' - x) v :=
  by
  have D := L.isDeep L₂ h
  have X := L.dyn
  have hell := L.A.ell
  obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num L.A
  choose k hk using D.arc
  have hl : ∀ i, Ld (Rb c) (2 ^ (n * i) * s + k i) v := fun i =>
    by
    have h1 := X.ld_iter L₂.A.C.land (n * i)
    rw [Function.iterate_mul, Function.iterate_fixed hv] at h1
    exact X.ld_add _ h1
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have hp : (2 : ℝ) ^ n * ((t' - t) / 2 ^ n) = t' - t := by field_simp
  obtain ⟨a, ha⟩ := L.A.C.per
  obtain ⟨a', ha'⟩ := L.A.C.per'
  have hpow : ∀ i, (2 : ℝ) ^ (n * (i + 1)) = 2 ^ n * 2 ^ (n * i) := fun i => by
    rw [← pow_add]; congr 1; ring
  constructor
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ i, 2 ^ (n * i) * s + k i ∈ Ioo (t' - (t' - t) / 2 ^ n) t' := fun i =>
      (hk i).resolve_left fun h2 =>
        hcon (2 ^ (n * i) * s + k i - t) (by linarith [h2.1]) (by linarith [h2.2])
          (by rw [add_sub_cancel]; exact hl i)
    refine
      no_seq L.hn (e := fun i => t' - (2 ^ (n * i) * s + k i))
        (fun i => by linarith [(h1 i).2]) (fun i => by linarith [(h1 i).1]) fun i => ?_
    refine
      int_eq (k := (2 ^ n * k i - k (i + 1) - a' : ℤ)) (by linarith [(h1 (i + 1)).2])
        (by linarith [(h1 (i + 1)).1]) (mul_pos p (by linarith [(h1 i).2])) ?_ ?_
    · have :=
        mul_lt_mul_of_pos_left
          (show t' - (2 ^ (n * i) * s + k i) < (t' - t) / 2 ^ n by linarith [(h1 i).1]) p
      rw [hp] at this; linarith
    · push_cast; rw [hpow]; linear_combination -ha'
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ i, 2 ^ (n * i) * s + k i ∈ Ioo t (t + (t' - t) / 2 ^ n) := fun i =>
      (hk i).resolve_right fun h2 =>
        hcon (t' - (2 ^ (n * i) * s + k i)) (by linarith [h2.2]) (by linarith [h2.1])
          (by rw [sub_sub_cancel]; exact hl i)
    refine
      no_seq L.hn (e := fun i => 2 ^ (n * i) * s + k i - t)
        (fun i => by linarith [(h1 i).1]) (fun i => by linarith [(h1 i).2]) fun i => ?_
    refine
      int_eq (k := (k (i + 1) - 2 ^ n * k i + a : ℤ)) (by linarith [(h1 (i + 1)).1])
        (by linarith [(h1 (i + 1)).2]) (mul_pos p (by linarith [(h1 i).1])) ?_ ?_
    · have :=
        mul_lt_mul_of_pos_left
          (show 2 ^ (n * i) * s + k i - t < (t' - t) / 2 ^ n by linarith [(h1 i).2]) p
      rw [hp] at this; linarith
    · push_cast; rw [hpow]; linear_combination ha

/-- **the next center separates `p` from what is behind the strip** -/
theorem sep_gap (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m) (hv : (f c)^[n]
    v = v) {i : ℕ} (hi : i < n) (hz : z ∈ fill c) (h1 : z ∉ Sp c n t t' y y' i) (h2 : z ≠ (f
    c)^[i] y')
    (h3 : InA (An (Rb c) z) (2 ^ i * t) (2 ^ i * t + gp t t' i)) : SepA (Rb c) ((f c)^[i] v)
        (An (Rb c) z) (An (Rb c) ((f c)^[i] y)) := by
  have X := L.dyn
  obtain ⟨⟨x₁, a1, a2, a3⟩, x₂, b1, b2, b3⟩ := L.halves L₂ h hv
  have p : (0 : ℝ) < 2 ^ i := by positivity
  set δ := 2 ^ i * ((t' - t) / 2 ^ n) with hδ
  have hδ0 : 0 < δ := L.δ_pos i
  have hg := L.two_le_gp hi
  have hg1 := gp_lt (t := t) (t' := t') i
  obtain ⟨k, hk⟩ := gp_eq (t := t) (t' := t') i
  have c1 : 0 < 2 ^ i * x₁ := by positivity
  have c2 : 2 ^ i * x₁ < δ := mul_lt_mul_of_pos_left a2 p
  have d1 : 0 < 2 ^ i * x₂ := by positivity
  have d2 : 2 ^ i * x₂ < δ := mul_lt_mul_of_pos_left b2 p
  refine ⟨2 ^ i * t + 2 ^ i * x₁, 2 ^ i * t + gp t t' i - 2 ^ i * x₂, ?_, ?_, by linarith,
      by linarith, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← mul_add]; exact X.ld_iter a3 i
  · rw [hk, show 2 ^ i * t' + k - 2 ^ i * x₂ = 2 ^ i * (t' - x₂) + k by ring]; exact X.ld_add k
      (X.ld_iter b3 i)
  · obtain ⟨j, hj⟩ := h3 x hx
    have hl : Ld (Rb c) (x + j) z := X.ld_add j hx
    -- a ray at `z` in the strip is excluded
    have key : ∀ s, 0 < s → Rb c (x + j) s ∉ Sp c n t t' y y' i := fun s hs hin => by
      have hy := X.mem_iter L.A.C.mem i
      have hy' := X.mem_iter (L.A.land_K L.A.l₃) i
      have hne : z ≠ (f c)^[i] y := fun e => L.gap hi.le (e ▸ hl) hj
      refine h1 (L.strip_sub (X.ry_conn hl) ⟨_, Or.inr ⟨s, hs, rfl⟩, hin⟩ (X.ry_disj hz hy hl
          (L.ld_u i) hne) (X.ry_disj hz hy hl (X.ld_iter L.A.C.land' i) hne) (X.ry_disj hz hy' hl
          (X.ld_iter L.A.l₃ i) h2)
        (X.ry_disj hz hy' hl (X.ld_iter L.A.l₄ i) h2) (Or.inl rfl))
    refine ⟨j, ?_, ?_⟩
    · by_contra! h4
      exact key 1 one_pos (by
        have hnear := L.near (i := i) (x := x + j - 2 ^ i * t)
          (by linarith [hj.1]) (by linarith) one_pos
        rwa [add_sub_cancel] at hnear)
    · by_contra! h4
      exact key 1 one_pos (by
        have hnear := L.near_v (i := i) (x := 2 ^ i * t + gp t t' i - (x + j))
          (by linarith [hj.2]) (by linarith) one_pos
        rwa [sub_sub_cancel] at hnear)
  · obtain ⟨j, ⟨h4, h5⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos x (2 ^ i * t)
    rw [zsmul_eq_mul, mul_one] at h4 h5
    have h6 := L.gap hi.le (X.ld_add j hx)
    by_cases h7 : x + j = 2 ^ i * t
    · exact ⟨j + 1, by push_cast; constructor <;> linarith⟩
    · have h8 : 2 ^ i * t + gp t t' i ≤ x + j := by by_contra! h8; exact h6 ⟨lt_of_le_of_ne h4
        (Ne.symm h7), h8⟩
      exact ⟨j, by constructor <;> linarith⟩

/-- all rays at the orbit of `y` are the rays `2^j t` -/
lemma rays (L : Lv c n t t' y y' K) (hs : SameOrb t t') {i : ℕ} {θ : ℝ}
    (h : Ld (Rb c) θ ((f c)^[i] y)) :
    ∃ j, j < n ∧ (∃ k : ℤ, θ = 2 ^ j * t + k) ∧ (f c)^[j] y = (f c)^[i] y :=
  by
  have hn := L.hn
  have X := L.dyn
  have key : ∀ x, Ld (Rb c) x y → SameOrb t x :=
    by
    rcases
      Tn.hyps.port.cases c L.hc y _ t L.per_pos rfl ⟨n, hn, L.A.C.perAng⟩ L.A.C.land with
      ⟨h2, -⟩ | h2
    · obtain ⟨m, hm⟩ := h2 t L.A.C.land
      exact absurd hm (L.A.C.exact _ L.per_pos (L.per_lt hs) m)
    · exact h2
  obtain ⟨a, ha⟩ := L.A.O.pow_mul i (θ := θ) (j := i) h
  have h1 := X.ld_iter h (n * i - i)
  rw [iter_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hn), L.fix_mul] at h1
  obtain ⟨b, k, hb⟩ := key _ h1
  have e : (2 : ℝ) ^ (n * i) = 2 ^ i * 2 ^ (n * i - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left i hn)]
  have h3 : θ = 2 ^ (i + b) * t + ((2 ^ i * k - a : ℤ) : ℝ) := by
    push_cast; rw [pow_add]; rw [e] at ha; linear_combination -ha + (2 : ℝ) ^ i * hb
  obtain ⟨k', hk'⟩ :=
    pow_eq_mod L.A.C.perAng (i := i + b) (j := (i + b) % n) (Nat.mod_mod _ _).symm
  have h4 : θ = 2 ^ ((i + b) % n) * t + ((k' + (2 ^ i * k - a) : ℤ) : ℝ) := by
    rw [h3, hk']
    push_cast; ring
  refine ⟨(i + b) % n, Nat.mod_lt _ hn, ⟨_, h4⟩, ?_⟩
  rw [h4] at h
  have h5 := X.ld_add (-(k' + (2 ^ i * k - a))) h
  rw [show
      2 ^ ((i + b) % n) * t + ((k' + (2 ^ i * k - a) : ℤ) : ℝ) +
          ((-(k' + (2 ^ i * k - a)) : ℤ) : ℝ) =
        2 ^ ((i + b) % n) * t
      by push_cast; ring] at h5
  exact tendsto_nhds_unique (L.ld_u _) h5

/-- **every other point is in one of the gaps** -/
theorem exists_gap (L : Lv c n t t' y y' K) (hs : SameOrb t t') {i₀ : ℕ} (hz : z ∈ fill c)
    (hne : z ≠ (f c)^[i₀] y) (hA : (An (Rb c) z).Nonempty) :
    ∃ i, i < n ∧ (f c)^[i] y = (f c)^[i₀] y ∧
      InA (An (Rb c) z) (2 ^ i * t) (2 ^ i * t + gp t t' i) := by
  classical
  have X := L.dyn
  have hn := L.hn
  obtain ⟨x₀, hx₀⟩ := hA
  have hx₀ : Ld (Rb c) x₀ z := hx₀
  -- the ray before `x₀`
  set F := (Finset.range n).filter fun j => (f c)^[j] y = (f c)^[i₀] y
  have hF : F.Nonempty := by
    obtain ⟨j, h1, -, h2⟩ := L.rays hs (L.ld_u i₀)
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩⟩
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image (fun j => Int.fract (x₀ - 2 ^ j * t)) hF
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  have hi1 := Finset.mem_range.1 hi1
  refine ⟨i, hi1, hi2, ?_⟩
  set e := Int.fract (x₀ - 2 ^ i * t) with he
  have he0 : 0 ≤ e := Int.fract_nonneg _
  have he1 : e < 1 := Int.fract_lt_one _
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x₀ + k = 2 ^ i * t + e :=
    ⟨-⌊x₀ - 2 ^ i * t⌋, by rw [he, Int.fract]; push_cast; ring⟩
  have hg := L.gp_pos hi1.le
  have hg1 := gp_lt (t := t) (t' := t') i
  have hlu := L.ld_u i
  have hlv := L.ld_v i
  have hl0 := X.ld_add k hx₀
  rw [hi2] at hlu hlv
  have e1 : e ≠ 0 := fun h => hne (tendsto_nhds_unique hl0 (by rw [hk, h, add_zero]; exact hlu))
  have e2 : e ≠ gp t t' i := fun h => hne (tendsto_nhds_unique hl0 (by rw [hk, h]; exact hlv))
  have e3 : e < gp t t' i := by
    by_contra! h
    have h : gp t t' i < e := lt_of_le_of_ne h e2.symm
    obtain ⟨j, j1, ⟨k', hk'⟩, j2⟩ := L.rays hs hlv
    have h5 := hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 j1, j2⟩)
    have h6 : x₀ - 2 ^ j * t = e - gp t t' i + ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    rw [h6, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h5
    linarith
  intro x hx
  have hx : Ld (Rb c) x z := hx
  have hp := X.mem_iter L.A.C.mem i₀
  refine arc_of X.toEx L.A.hJ hp hlu hlv (by linarith) (by linarith) (X.pair_conn hl0 hx)
    ?_ ?_ one_pos one_pos (θ₁ := x₀ + k)
    (by rw [hk]; exact ⟨by linarith [lt_of_le_of_ne he0 e1.symm], by linarith⟩)
    (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)) (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  · exact (X.ry_disj hz hp hl0 hlu hne).union_left (X.ry_disj hz hp hx hlu hne)
  · exact (X.ry_disj hz hp hl0 hlv hne).union_left (X.ry_disj hz hp hx hlv hne)

/-- **the next center separates `p` from every point outside of the strips** -/
theorem sep_pt (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m)
    (hv : (f c)^[n] v = v) (hs : SameOrb t t') {i₀ : ℕ} (hz : z ∈ fill c)
    (hne : z ≠ (f c)^[i₀] y) (hA : (An (Rb c) z).Nonempty)
    (h1 : ∀ i < n, z ∉ Sp c n t t' y y' i) (h2 : ∀ i < n, z ≠ (f c)^[i] y') :
    ∃ i, SepA (Rb c) ((f c)^[i] v) (An (Rb c) z) (An (Rb c) ((f c)^[i₀] y)) :=
  by
  obtain ⟨i, hi, e, hg⟩ := L.exists_gap hs hz hne hA
  exact ⟨i, by rw [← e]; exact L.sep_gap L₂ h hv hi hz (h1 i hi) (h2 i hi) hg⟩

/-- **two points in different strips at one point are separated there** -/
theorem sep_strips (L : Lv c n t t' y y' K) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (e : (f c)^[i] y = (f c)^[j] y) {p p' : ℂ} (hp : p ∈ fill c)
    (hp' : p' ∈ fill c) (h : p ∈ Sp c n t t' y y' i) (h' : p' ∈ Sp c n t t' y y' j) :
    SepA (Rb c) ((f c)^[i] y) (An (Rb c) p) (An (Rb c) p') :=
  by
  refine
    ⟨_, _, L.ld_u i, L.ld_v i, by linarith [L.gp_pos hi.le], by
      linarith [gp_lt (t := t) (t' := t') i], fun x hx => ?_, fun x hx => ?_⟩
  · exact
      L.ang_in hi one_pos (L.ray_strip hi.le hp h hx (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  · exact
      L.ang_out hi hj hij e one_pos
        (L.ray_strip hj.le hp' h' hx (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))

end Lv
end MLC.Rg
