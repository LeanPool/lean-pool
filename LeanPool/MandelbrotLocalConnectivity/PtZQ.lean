/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZP
public import LeanPool.MandelbrotLocalConnectivity.ReB
public import LeanPool.MandelbrotLocalConnectivity.PtZO

/-! # The comparison map (`Re.Cmp`), IV

`notes-review/PartB-blueprint.md`, section 8 (first half); `notes-review/PartB-proof-2.md`, 4.2.
* `exists_F`: **the comparison map for the level `N`**: the Böttcher conjugacy on the good rays of
  the level `N` and for potential `≥ δ₀`; it maps the first `n N` points of the critical orbit to
  those of the other parameter. `F₀` of `exists_F0`, followed by a map that moves one point in
  each strip;
* `Same`: "the same point" for both parameters;
* `cmp_of`: **`Re.Cmp`**, if the loops `w` are made of the same points for both parameters (`hw`),
  and the paths `E j 1` start with the same points and then stay in the open sector of the level
  `l * j + 1` (`hE`).
The parameters are given by chains with the same angles, as in `fam_two`, and the data `Rg.Lv` of
all levels (`exists_lvs`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Tun (Po Co)
open MLC.Btt (Rb)
open MLC.PBw (Lnd QcH)
open MLC.Re (pt Pts Orb Side Cmb Cmp)
open MLC.Nc (Chain)

/-! ## 1. The levels -/

/-- the levels of an infinite chain, with the data of the pull-back -/
structure Lvs (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (K : ℕ → Set ℂ) : Prop where
  po : ∀ m, 1 ≤ m → Po (n m) (t m) (t' m) (ρ m)
  mem : ∀ m, 1 ≤ m → c ∈ Co (n m) (t m) (t' m) (ρ m) ∧ c ≠ ρ m
  lt : ∀ m, n m < n (m + 1)
  lv : ∀ m, 1 ≤ m → Lv c (n m) (t m) (t' m) (y m) (y' m) (K m)

theorem exists_lvs {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (h : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) : ∃ y' K, Lvs c n t t' ρ y y' K :=
  by
  have h1 :
    ∀ m,
      1 ≤ m →
        Po (n m) (t m) (t' m) (ρ m) ∧
          (c ∈ Co (n m) (t m) (t' m) (ρ m) ∧ c ≠ ρ m) ∧ Ld (Rb c) (t m) (y m) :=
    fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have C := h (k + 1) hm
    exact ⟨C.po k (by omega), C.mem k (by omega), (C.land k (by omega)).1⟩
  have h2 : ∀ m, ∃ y' K, 1 ≤ m → Lv c (n m) (t m) (t' m) (y m) y' K := fun m =>
    by
    by_cases hm : 1 ≤ m
    · obtain ⟨a, b, d⟩ := h1 m hm
      obtain ⟨y', K, L⟩ := exists_lv a b.1 b.2 d
      exact ⟨y', K, fun _ => L⟩
    · exact ⟨0, ∅, fun h => absurd h hm⟩
  choose y' K h3 using h2
  exact
    ⟨y', K, fun m hm => (h1 m hm).1, fun m hm => (h1 m hm).2.1, fun m =>
      ((h (m + 1) (by omega)).lt m (by omega)).1, h3⟩

namespace Lvs
variable {c c' : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' v v' : ℕ → ℂ} {K K' : ℕ → Set ℂ}
  (L : Lvs c n t t' ρ y y' K) (L' : Lvs c' n t t' ρ v v' K')
include L

/-- the angles of a deeper level are inside -/
lemma ang {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : t m ≤ t (m + k) ∧ t' (m + k) ≤ t' m := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have A := L.lv (m + k) (by omega); have B := L.lv (m + (k + 1)) (by omega)
    obtain ⟨h1, h2⟩ := Tn.angs_in A.hc A.A.C B.A.C (A.deeper B (L.lt (m + k))).1
    exact ⟨ih.1.trans h1.1.le, h2.2.le.trans ih.2⟩

lemma gd {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') {θ : ℝ} (hθ : Gd (t m) (t' m) θ) :
    Gd (t m') (t' m') θ :=
  by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact gd_mono hθ (L.ang hm k).1 (L.ang hm k).2

/-- the four boundary rays are good -/
lemma four {m : ℕ} (hm : 1 ≤ m) :
    Gd (t m) (t' m) (t m) ∧
      Gd (t m) (t' m) (t' m) ∧
        Gd (t m) (t' m) (t m + (t' m - t m) / 2 ^ n m) ∧
          Gd (t m) (t' m) (t' m - (t' m - t m) / 2 ^ n m) :=
  ⟨(gd_ends (L.po m hm)).1, (gd_ends (L.po m hm)).2,
    (gd_inner (L.po m hm) (L.mem m hm).1 (L.mem m hm).2).1,
    (gd_inner (L.po m hm) (L.mem m hm).1 (L.mem m hm).2).2⟩

omit L in
lemma _root_.MLC.Pt.pt_succ (c : ℂ) (i : ℕ) : pt c (i + 1) = (f c)^[i] c := by
  rw [Re.pt, Function.iterate_succ_apply]; congr 1; simp [f]

/-- the critical value is in the open sector -/
lemma val {m : ℕ} (hm : 1 ≤ m) : c ∈ Sec' (Rb c) (n m) (y m) (y' m) (t m) (t' m) :=
  ((L.lv m hm).K_sub (L.lv (m + 1) (by omega)) (L.lt m)).2 (L.lv (m + 1) (by omega)).I.cmem

lemma orb {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : pt c (i + 1) ∈ Sp c (n m) (t m) (t' m) (y m) (y' m) i := by
  rw [pt_succ]; exact mem_image_of_mem _ (L.val hm)

lemma gr_pt (i : ℕ) : Gr c (pt c (i + 1)) = 0 := by
  have A := L.lv 1 le_rfl
  rw [pt_succ]
  exact A.dyn.gK _ (A.dyn.mem_iter (A.I.sub A.I.cmem) i)

/-! ## 2. The comparison map -/

include L' in
/-- **The comparison map for the level `N`** -/
theorem exists_F {N : ℕ} (hN : 1 ≤ N) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ F : ℂ ≃ₜ ℂ,
      QcH F ∧
        (∀ θ u, 0 < u → (δ₀ ≤ u ∨ Gd (t N) (t' N) θ) → F (Rb c θ u) = Rb c' θ u) ∧
          ∀ i < n N, F (pt c (i + 1)) = pt c' (i + 1) :=
  by
  have A := L.lv N hN; have A' := L'.lv N hN
  have X := A.dyn; have X' := A'.dyn
  obtain ⟨g1, g2, g3, g4⟩ := L.four hN
  obtain ⟨F₀, hq, h0⟩ :=
    exists_F0 (L.po N hN) (L.mem N hN).1 (L.mem N hN).2 (L'.mem N hN).1 (L'.mem N hN).2 hδ
  have low : ∀ i, Gr c' (F₀ (pt c (i + 1))) < δ₀ := fun i =>
    by
    by_contra h
    push Not at h
    obtain ⟨θ, u, hu, e⟩ :=
      A'.A.sur (F₀ (pt c (i + 1))) fun h1 => by rw [X'.gK _ h1] at h; linarith
    rw [e, X'.gr _ _ hu] at h
    rw [← h0 θ u hu (Or.inl h)] at e
    have h2 := L.gr_pt i
    rw [F₀.injective e, X.gr _ _ hu] at h2; linarith
  have lo : IsOpen {z | Gr c' z < δ₀} := isOpen_lt X'.gc continuous_const
  obtain ⟨T, hT, t1, t2⟩ :=
    move_pts (U := fun i => Sp c' (n N) (t N) (t' N) (v N) (v' N) i ∩ {z | Gr c' z < δ₀})
      (a := fun i => F₀ (pt c (i + 1))) (b := fun i => pt c' (i + 1)) (n N)
      (fun i hi =>
        ⟨(A'.strip_open i).inter lo, strip_low A' g1 g2 g3 g4 hi hδ,
          ⟨strip_map A A' g1 g2 g3 g4 hδ h0 hi (L.orb hN i), low i⟩, L'.orb hN i, by
          rw [mem_ofPred_eq, L'.gr_pt]; exact hδ⟩)
      fun i hi j hj hij =>
      (A'.strip_disj hij hi hj).mono inter_subset_left inter_subset_left
  refine ⟨F₀.trans T, Rd.Qc.trans hq hT, fun θ u hu h => ?_, t1⟩
  rw [Homeomorph.trans_apply, h0 θ u hu h]
  refine t2 _ fun i hi h1 => ?_
  rcases h with h | h
  · have h2 : Gr c' (Rb c' θ u) < δ₀ := h1.2
    rw [X'.gr _ _ hu] at h2; linarith
  · exact (strip_good A' hi h).1 u hu h1.1

end Lvs

/-! ## 3. The same points -/

/--
`z` and `z'` are the points with one angle and one potential for `c` and `c'` (the potential is `≥
δ₀`, or the angle is good for `t, t'`), or the landing points of one good ray
-/
def Same (c c' : ℂ) (δ₀ t t' : ℝ) (z z' : ℂ) : Prop :=
  (∃ θ u, 0 < u ∧ (δ₀ ≤ u ∨ Gd t t' θ) ∧ z = Rb c θ u ∧ z' = Rb c' θ u) ∨
    ∃ θ, Gd t t' θ ∧ Ld (Rb c) θ z ∧ Ld (Rb c') θ z'

section
variable {c c' z z' : ℂ} {δ₀ t t' : ℝ}

lemma Same.mono {s s' : ℝ} (h : Same c c' δ₀ t t' z z') (hg : ∀ θ, Gd t t' θ → Gd s s' θ) :
    Same c c' δ₀ s s' z z' :=
  h.imp (fun ⟨θ, u, h1, h2, h3⟩ => ⟨θ, u, h1, h2.imp id (hg θ), h3⟩) fun ⟨θ, h1, h2⟩ =>
    ⟨θ, hg θ h1, h2⟩

lemma Same.map (h : Same c c' δ₀ t t' z z') {F : ℂ ≃ₜ ℂ}
    (hF : ∀ θ u, 0 < u → (δ₀ ≤ u ∨ Gd t t' θ) → F (Rb c θ u) = Rb c' θ u) : F z = z' :=
  by
  rcases h with ⟨θ, u, h1, h2, rfl, rfl⟩ | ⟨θ, h1, h2, h3⟩
  · exact hF θ u h1 h2
  · exact tendsto_nhds_unique ((ld_map fun u hu => hF θ u hu (Or.inr h1)).1 h2) h3

lemma Same.iter {S S' : Set ℂ} {g g' : ℂ → ℝ} (h : Same c c' δ₀ t t' z z')
    (X : Dyn (Rb c) S (f c) g) (X' : Dyn (Rb c') S' (f c') g') (i : ℕ) :
    Same c c' δ₀ t t' ((f c)^[i] z) ((f c')^[i] z') :=
  by
  rcases h with ⟨θ, u, h1, h2, rfl, rfl⟩ | ⟨θ, h1, h2, h3⟩
  · exact
      Or.inl
        ⟨2 ^ i * θ, 2 ^ i * u, by positivity,
          h2.imp (fun h => h.trans (le_mul_of_one_le_left h1.le (one_le_pow₀ one_le_two)))
            fun h => gd_up h i,
          X.step_iter _ _ _ h1, X'.step_iter _ _ _ h1⟩
  · exact Or.inr ⟨2 ^ i * θ, gd_up h1 i, X.ld_iter h2 i, X'.ld_iter h3 i⟩

end

/-- a path is homotopic to an equal one -/
lemma lnd_eq {P : Set ℂ} {α β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1))
    (h : EqOn α β (Icc 0 1)) (hP : ∀ t ∈ Ico (0 : ℝ) 1, β t ∈ P) : Lnd P α β :=
  ⟨fun q => β q.2, hβ.comp continuousOn_snd fun _ hq => hq.2, fun _ ht =>
    ⟨(h ht).symm, rfl⟩, fun _ _ => ⟨(h Re.i0).symm, (h Re.i1).symm⟩, fun _ _ _ ht =>
    hP _ ht⟩

/-! ## 4. `Cmp` -/

section
variable {c c' : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' v v' : ℕ → ℂ} {K K' : ℕ → Set ℂ}
  (L : Lvs c n t t' ρ y y' K) (L' : Lvs c' n t t' ρ v v' K')
include L

omit L in
/-- the paths `E j κ` are the images of `E j 1` -/
lemma E_iter {l : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ} (S : Side c n l Q r Λ R C δ₀) (j : ℕ) :
    ∀ i < n (l * j + 1), ∀ s ∈ Icc (0 : ℝ) 1, S.E j (i + 1) s = (f c)^[i] (S.E j 1 s) :=
  by
  intro i
  induction i with
  | zero => exact fun _ _ _ => rfl
  | succ i ih =>
    intro hi s hs
    rw [S.E_step j (i + 1) (by omega) hi s hs, ih (by omega) s hs,
      Function.iterate_succ_apply']

include L' in
/-- **`Cmp` for the actual sides**: `hw` and `hE` are what is used of the paths. -/
theorem cmp_of {l : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ} (hδ : 0 < δ₀)
    (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀)
    (hw :
      ∀ j,
        ∀ κ ∈ Icc 1 (n (l * j + 1)),
          ∀ κ' ∈ Icc 1 (n (l * j + 1)),
            κ % n (l * j) = κ' % n (l * j) →
              ∀ s ∈ Icc (0 : ℝ) 1,
                Same c c' δ₀ (t (l * j + 1)) (t' (l * j + 1)) (S.w j κ κ' s)
                  (S'.w j κ κ' s))
    (hE :
      ∀ j,
        ∃ s₀,
          0 ≤ s₀ ∧
            s₀ < 1 ∧
              (∀ s ∈ Icc 0 s₀,
                  Same c c' δ₀ (t (l * j + 1)) (t' (l * j + 1)) (S.E j 1 s) (S'.E j 1 s)) ∧
                ∀ s ∈ Icc s₀ 1,
                  S.E j 1 s ∈
                      Sec' (Rb c) (n (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
                        (t (l * j + 1)) (t' (l * j + 1)) ∧
                    S'.E j 1 s ∈
                      Sec' (Rb c') (n (l * j + 1)) (v (l * j + 1)) (v' (l * j + 1))
                        (t (l * j + 1)) (t' (l * j + 1))) :
    Cmp S S' := by
  intro J
  obtain ⟨F, hq, h1, h2⟩ := L.exists_F L' (N := l * J + 1) (by omega) hδ
  have h3 : ∀ κ ∈ Icc 1 (n (l * J + 1)), F (pt c κ) = pt c' κ := fun κ hκ =>
    by
    have := h2 (κ - 1) (by have := hκ.1; have := hκ.2; omega)
    rwa [Nat.sub_add_cancel hκ.1] at this
  have hsub : ∀ m, Pts c' m ⊆ Orb c' := fun m => image_mono fun _ h => h.1
  have hmono : StrictMono n := strictMono_nat_of_lt_succ L.lt
  refine
    ⟨F, hq, fun θ u hu => h1 θ u (hδ.trans_le hu) (Or.inl hu), h3, fun j hj κ hκ =>
      ⟨?_, fun κ' hκ' hm => ?_⟩⟩
  · set m := l * j + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ l * J + 1 := by have := Nat.mul_le_mul_left l hj; omega
    have A := L.lv m hm1; have A' := L'.lv m hm1
    obtain ⟨g1, g2, g3, g4⟩ := L.four hm1
    have hF : ∀ θ u, 0 < u → (δ₀ ≤ u ∨ Gd (t m) (t' m) θ) → F (Rb c θ u) = Rb c' θ u :=
      fun θ u hu h => h1 θ u hu (h.imp id fun h => L.gd hm1 hmN h)
    obtain ⟨i, rfl⟩ : ∃ i, κ = i + 1 := ⟨κ - 1, by have := hκ.1; omega⟩
    have hi : i < n m := hκ.2
    obtain ⟨s₀, a0, a1, a2, a3⟩ := hE j
    obtain ⟨b1, b2, b3, b4⟩ := S.E_pth j _ hκ
    obtain ⟨b1', b2', b3', b4'⟩ := S'.E_pth j _ hκ
    have e : ∀ s ∈ Icc 0 s₀, F (S.E j (i + 1) s) = S'.E j (i + 1) s := fun s hs =>
      by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans a1.le⟩
      rw [E_iter S j i hi s hs', E_iter S' j i hi s hs']
      exact ((a2 s hs).iter A.dyn A'.dyn i).map hF
    have hd : 0 < 1 - s₀ := by linarith
    have k1 : ∀ u ∈ Icc (0 : ℝ) 1, s₀ + (1 - s₀) * u ∈ Icc s₀ 1 := fun u hu =>
      ⟨by have := mul_nonneg hd.le hu.1; linarith, by nlinarith [hu.2]⟩
    have k2 : ∀ u ∈ Ico (0 : ℝ) 1, s₀ + (1 - s₀) * u ∈ Ico (0 : ℝ) 1 := fun u hu =>
      ⟨a0.trans (k1 u (Ico_subset_Icc_self hu)).1, by nlinarith [hu.2]⟩
    have k3 : ∀ u ∈ Icc (0 : ℝ) 1, s₀ + (1 - s₀) * u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨a0.trans (k1 u hu).1, (k1 u hu).2⟩
    have e1 : F (S.E j (i + 1) 1) = pt c' (i + 1) := by
      rw [b3, h3 _ ⟨by omega, hi.trans_le (hmono.monotone hmN)⟩]
    have ct : ContinuousOn (fun u : ℝ => s₀ + (1 - s₀) * u) (Icc 0 1) := by fun_prop
    refine lnd_tail a0 a1 (F.continuous.comp_continuousOn b1) e (fun s hs => ?_) ?_
    · rw [Function.comp, e s hs];
      exact
        b4' s
          ⟨hs.1, hs.2.trans_lt a1⟩
            -- the last part, in the strip
    have key :=
      lnd_sc (V := Sp c' (n m) (t m) (t' m) (v m) (v' m) i) (α := fun u =>
        (F ∘ S.E j (i + 1)) (s₀ + (1 - s₀) * u)) (β := fun u =>
        S'.E j (i + 1) (s₀ + (1 - s₀) * u)) (A'.strip_open i) (strip_sc A' hi)
        (fun h => (strip_good A' hi g1).1 1 one_pos (h ▸ mem_univ _))
        ((F.continuous.comp_continuousOn b1).comp ct k3) (b1'.comp ct k3)
        (fun u hu => by
          simp only [Function.comp]; rw [E_iter S j i hi _ (k3 u hu)]
          exact strip_map A A' g1 g2 g3 g4 hδ hF hi (mem_image_of_mem _ (a3 _ (k1 u hu)).1))
        (fun u hu => by
          rw [E_iter S' j i hi _ (k3 u hu)]
          exact mem_image_of_mem _ (a3 _ (k1 u hu)).2)
        (fun u hu h =>
          by
          simp only [Function.comp, mul_one, add_sub_cancel] at h
          have h4 := F.injective h
          rw [b3] at h4
          exact b4 _ (k2 u hu) (h4 ▸ mem_image_of_mem _ hκ))
        (fun u hu h =>
          by
          simp only [Function.comp, mul_one, add_sub_cancel] at h
          rw [e1] at h
          exact b4' _ (k2 u hu) (h ▸ mem_image_of_mem _ hκ))
        (by simp only [Function.comp, mul_zero, add_zero]; exact e s₀ ⟨a0, le_rfl⟩)
        (by simp only [Function.comp, mul_one, add_sub_cancel]; rw [e1, b3'])
    obtain ⟨k, l1, l2, l3, l4⟩ := key
    refine ⟨k, l1, l2, l3, fun s hs u hu => ?_⟩
    obtain ⟨p1, p2⟩ := l4 s hs u hu
    rintro ⟨κ', hκ', h5⟩
    obtain ⟨i', rfl⟩ : ∃ i', κ' = i' + 1 := ⟨κ' - 1, by have := hκ'.1; omega⟩
    have hi' : i' < n m := hκ'.2
    by_cases hii : i' = i
    · subst hii
      refine p2 ?_
      simp only [Function.comp, mul_one, add_sub_cancel, mem_singleton_iff]
      rw [e1, h5]
    · exact disjoint_left.1 (A'.strip_disj hii hi' hi) (h5 ▸ L'.orb hm1 i') p1
  · have hmN : l * j + 1 ≤ l * J + 1 := by have := Nat.mul_le_mul_left l hj; omega
    have h4 := S'.loop j κ hκ κ' hκ' hm
    refine lnd_eq h4.cont.2 (fun s hs => ?_) fun s hs h => h4.mem.2 s hs (hsub _ h)
    exact ((hw j κ hκ κ' hκ' hm s hs).mono fun θ h => L.gd (by omega) hmN h).map h1

end
end MLC.Pt
