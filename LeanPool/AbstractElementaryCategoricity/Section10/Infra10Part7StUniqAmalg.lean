/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-357
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: uniqueness of products over one λ₀-model: each entry realizes the unique nonalgebraic
  extension of p₀ over a model containing the base and the earlier entries (Proposition 10.2:
  "over every M₀ ≤_K A ∈ K of size λ₀, there is exactly one nonalgebraic extension of p₀";
  Definition 10.3: "independent if its type over M₀ ... is the product of the corresponding
  copies of p₀"). Two products of the same length over the same λ₀-model have the same type over
  it; computed in λ₀-sections, so amalgamation at the closed level λ₀ applies.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product
  with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $
  tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Two equally long products of copies of `p₀` over the same λ₀-model `A`, in λ₀-models `X`
and `Y`, amalgamate over `A` with one list sent to the other. -/
theorem infra_10_7_st_uniq_amalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (A X Y : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (b : Language.Embedding K.τ A.carrier
      Y.carrier)
    (hA : K.Mem A) (hX : K.Mem X) (hY : K.Mem Y) (hfa : K.Strong fa) (ha : K.Strong a)
    (hb : K.Strong b) (hAc : Model.card A = D.lam0) (hXc : Model.card X = D.lam0)
    (hYc : Model.card Y = D.lam0) (u : List X.carrier) (w : List Y.carrier)
    (hlen : u.length = w.length) (hu : IsProductOverModel D fa a u)
    (hw : IsProductOverModel D fa b w) :
    ∃ (P : Model K.τ) (p : Language.Embedding K.τ X.carrier P.carrier)
      (q : Language.Embedding K.τ Y.carrier P.carrier),
      K.Mem P ∧ K.Strong p ∧ K.Strong q ∧ Model.card P = D.lam0 ∧ (∀ x, p (a x) = q (b x)) ∧
      u.map p = w.map q := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hL := hD0.closedLevel
  have key : ∀ k, k ≤ u.length → ∃ (P : Model K.τ) (p : Language.Embedding K.τ X.carrier P.carrier)
      (q : Language.Embedding K.τ Y.carrier P.carrier),
      K.Mem P ∧ K.Strong p ∧ K.Strong q ∧ Model.card P = D.lam0 ∧ (∀ x, p (a x) = q (b x)) ∧
      ∀ (j : ℕ) (hj : j < k) (h1 : j < u.length) (h2 : j < w.length), p u[j] = q w[j] := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨P, p, q, hP, hp, hq, hPc, hpq⟩ := hL.amalgamation A X Y a b hA hX hY ha hb hAc hXc hYc
      exact ⟨P, p, q, hP, hp, hq, hPc, hpq, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hk1 : k < u.length := hk
      have hk2 : k < w.length := hlen ▸ hk1
      obtain ⟨P, p, q, hP, hp, hq, hPc, hpq, hpre⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Mu, ku, bu, hMu, hku, hbu, hMuc, hkbu, hprevu, houtu⟩ := hu.2 ⟨k, hk1⟩
      obtain ⟨Mw, kw, bw, hMw, hkw, hbw, hMwc, hkbw, hprevw, houtw⟩ := hw.2 ⟨k, hk2⟩
      have hcP : K.Strong ((p.comp a).comp fa) := K.strong_trans _ _ hfa (K.strong_trans _ _ ha hp)
      obtain ⟨R, ι, z, hR, hι, hRc, hz, hzout⟩ := D.exists_ext P ((p.comp a).comp fa) hP hcP hPc
      -- the entries realize `p₀` over the copy of `M₀` in `P`
      have hxr : D.realizes P ((p.comp a).comp fa) (p u[k]) :=
        (D.realizes_strong hD (a.comp fa) p hX hP (K.strong_trans _ _ hfa ha) hp _).mpr
          (hu.1 _ (List.getElem_mem hk1))
      have hyr : D.realizes P ((p.comp a).comp fa) (q w[k]) := by
        have h0 := (D.realizes_strong hD (b.comp fa) q hY hP (K.strong_trans _ _ hfa hb) hq _).mpr
          (hw.1 _ (List.getElem_mem hk2))
        have he : q.comp (b.comp fa) = (p.comp a).comp fa := by ext m; simp [hpq]
        rw [he] at h0; exact h0
      -- first identification: `u[k]` with `z` over the witness model of `u`
      have eu1 : (p.comp ku).comp (bu.comp fa) = (p.comp a).comp fa := by ext m; simp [hkbu]
      have eu2 : ((ι.comp p).comp ku).comp (bu.comp fa) = ι.comp ((p.comp a).comp fa) := by
        ext m; simp [hkbu]
      obtain ⟨W1, g1, g2, hW1, hg1, hg2, hg12, hagr1⟩ := D.unique_ext Mu (bu.comp fa) P R
        (p.comp ku) ((ι.comp p).comp ku) (p u[k]) z hMu (K.strong_trans _ _ hfa hbu) hMuc hP hR
          hPc hRc
        (K.strong_trans _ _ hku hp) (K.strong_trans _ _ hku (K.strong_trans _ _ hp hι))
        (by rw [eu1]; exact hxr) (by rw [eu2]; exact hz)
        (fun y h => houtu y (p.injective (by simpa using h)))
        (fun y h => hzout _ (by simpa using h))
      -- second identification: `w[k]` with `z` over the witness model of `w`
      have ew1 : (q.comp kw).comp (bw.comp fa) = (p.comp a).comp fa := by ext m; simp [hkbw, hpq]
      have ew2 : ((ι.comp q).comp kw).comp (bw.comp fa) = ι.comp ((p.comp a).comp fa) := by
        ext m; simp [hkbw, hpq]
      obtain ⟨W2, g1', g2', hW2, hg1', hg2', hg12', hagr2⟩ := D.unique_ext Mw (bw.comp fa) P R
        (q.comp kw) ((ι.comp q).comp kw) (q w[k]) z hMw (K.strong_trans _ _ hfa hbw) hMwc hP hR
          hPc hRc
        (K.strong_trans _ _ hkw hq) (K.strong_trans _ _ hkw (K.strong_trans _ _ hq hι))
        (by rw [ew1]; exact hyr) (by rw [ew2]; exact hz)
        (fun y h => houtw y (q.injective (by simpa using h)))
        (fun y h => hzout _ (by simpa using h))
      -- cut both amalgams to λ₀ and amalgamate them over `R`
      obtain ⟨S1, s1, e1, f1, hS1, hs1, he1, hf1, hS1c, hse1, hsf1⟩ :=
        exists_section_two K D.lam0 hls0 hinf hW1 g1 g2 hg1 hg2 hPc hRc
      obtain ⟨S2, s2, e2, f2, hS2, hs2, he2, hf2, hS2c, hse2, hsf2⟩ :=
        exists_section_two K D.lam0 hls0 hinf hW2 g1' g2' hg1' hg2' hPc hRc
      obtain ⟨P', t1, t2, hP', ht1, ht2, hP'c, ht⟩ := hL.amalgamation R S1 S2 f1 f2 hR hS1 hS2
        hf1 hf2 hRc hS1c hS2c
      have L1 : ∀ y, t1 (e1 (p (ku y))) = t2 (f2 (ι (p (ku y)))) := by
        intro y
        have : e1 (p (ku y)) = f1 (ι (p (ku y))) := s1.injective (by
          rw [hse1, hsf1]; simpa using hagr1 y)
        rw [this, ht]
      have L2 : ∀ y, t2 (e2 (q (kw y))) = t2 (f2 (ι (q (kw y)))) := by
        intro y
        have : e2 (q (kw y)) = f2 (ι (q (kw y))) := s2.injective (by
          rw [hse2, hsf2]; simpa using hagr2 y)
        rw [this]
      refine ⟨P', (t1.comp e1).comp p, (t2.comp e2).comp q, hP',
        K.strong_trans _ _ hp (K.strong_trans _ _ he1 ht1),
        K.strong_trans _ _ hq (K.strong_trans _ _ he2 ht2), hP'c, ?_, ?_⟩
      · intro x
        have h1 := L1 (bu x)
        have h2 := L2 (bw x)
        rw [hkbu] at h1; rw [hkbw] at h2
        simp only [Language.Embedding.comp_apply]
        rw [h1, h2, hpq]
      · intro j hj h1 h2
        simp only [Language.Embedding.comp_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
        · obtain ⟨y, hy⟩ := hprevu ⟨j, h1⟩ (Fin.lt_def.mpr hjk)
          obtain ⟨y', hy'⟩ := hprevw ⟨j, h2⟩ (Fin.lt_def.mpr hjk)
          have e1' := L1 y
          have e2' := L2 y'
          simp only [List.get_eq_getElem] at hy hy'
          rw [hy] at e1'; rw [hy'] at e2'
          rw [e1', e2', hpre j hjk h1 h2]
        · subst hjk
          have hx : e1 (p u[j]) = f1 z := s1.injective (by rw [hse1, hsf1, hg12])
          have hy : e2 (q w[j]) = f2 z := s2.injective (by rw [hse2, hsf2, hg12'])
          rw [hx, hy, ht]
  obtain ⟨P, p, q, hP, hp, hq, hPc, hpq, hall⟩ := key u.length le_rfl
  refine ⟨P, p, q, hP, hp, hq, hPc, hpq, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro j h1 h2
  simp only [List.getElem_map]
  exact hall j (by simpa using h1) (by simpa using h1) (by simpa using h2)

end
end AEC
