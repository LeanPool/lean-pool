/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Localization.MaximalQuotientRing
public import LeanPool.Dart.Proofs.Annihilators.Singular
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Johnson–Utumi: `Qˡ_max` of a left nonsingular ring is regular and left self-injective

For a left nonsingular ring `B` (`IsLeftNonsingular B`: only `0` has an essential left
annihilator), Utumi's maximal left quotient ring `Q = Qˡ_max(B)` (`MaxLeftQuotientRing B`) is
**von Neumann regular** and **left self-injective**.  (R. E. Johnson, *The extended centralizer
of a ring over a module*, Proc. AMS **2** (1951) 891–895; Y. Utumi, *On quotient rings*, Osaka
Math. J. **8** (1956) 1–18; textbook form: K. R. Goodearl, *Ring Theory: Nonsingular Rings and
Modules* (1976), **Theorem 2.31, p. 60**, and S. K. Berberian, *Baer \*-rings* typescript
**21.2, p. 105**.)

The proofs here work directly with the direct-limit model `lim→ Hom_B(D, B)` and avoid injective
hulls altogether:

* `isDenseLeftIdeal_of_isEssential`: over a left nonsingular ring, essential left ideals are
  dense (Lambek's "rational"), so the direct limit may be taken over essential left ideals
  (Goodearl 2.31's first step).
* `MaxLeftQuotientRing.isVonNeumannRegular`: for `q = [f]`, `f : D → B`, split `D ⊇ ker f ⊕ D'`
  with `D' = D ⊓ L`, `L` a complement of `ker f`; `f` is injective on `D'`; with `N` a complement
  of `f(D')` the map `g : f(D') ⊕ N → B`, `f x + n ↦ x`, satisfies `f g f = f` on the essential
  left ideal `ker f ⊕ D'`.  (Johnson's argument, Goodearl 2.31 / Lambek §4.4 Prop. 3.)
* `MaxLeftQuotientRing.injective`: Baer's criterion.  For a left ideal `I` of `Q` and
  `φ : I → Q`, the left ideal `I₁ = {b ∈ B | b ∈ I, φ(b) ∈ B}` of `B` plus a complement `C` is
  essential, hence dense; `f(x + c) = φ(x)` defines `q = [f]`, and `φ(a) - a q` is killed by a
  dense left ideal of `B` for every `a ∈ I`, hence vanishes
  (`eq_zero_of_forall_ofRing_mul_eq_zero`).
-/

@[expose] public section



namespace DartLean

universe u

variable {B : Type u} [Ring B]

/-- A dense left ideal is essential. -/
theorem IsDenseLeftIdeal.isEssential {D : Submodule B B} (hD : IsDenseLeftIdeal D) :
    IsEssential D := by
  intro K hK hc
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨r, hr, hrx⟩ := hD x x hx0
  have hmem : r * x ∈ D ⊓ K := ⟨hr, K.smul_mem r hxK⟩
  rw [hc, Submodule.mem_bot] at hmem
  exact hrx hmem

/-- **Over a left nonsingular ring, essential left ideals are dense.**  For `y` and `x ≠ 0`, the
left ideal `{r | r y ∈ D}` is essential (`essential_comap`); if it annihilated `x`, then `l(x)`
would be essential and `x = 0`. -/
theorem isDenseLeftIdeal_of_isEssential (hns : IsLeftNonsingular B) {D : Submodule B B}
    (hD : IsEssential D) : IsDenseLeftIdeal D := by
  intro y x hx
  by_contra h
  push Not at h
  refine hx (hns x (IsEssential.mono ?_ (essential_comap (LinearMap.toSpanSingleton B B y) hD)))
  intro r hr
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hr
  exact mem_leftAnnihilator_singleton.2 (h r hr)

namespace DenseHom

theorem map_neg (f : DenseHom B) {x : B} (hx : x ∈ f.dom) : f.toFun (-x) = -f.toFun x := by
  simpa using f.map_mul' (-1) x hx

theorem map_sub (f : DenseHom B) {x y : B} (hx : x ∈ f.dom) (hy : y ∈ f.dom) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, f.map_add' x hx (-y) (f.dom.neg_mem hy), f.map_neg hy, ← sub_eq_add_neg]

end DenseHom

namespace MaxLeftQuotientRing

/-- An element of `Qˡ_max(B)` annihilated on the left by a dense left ideal of `B` is zero. -/
theorem eq_zero_of_forall_ofRing_mul_eq_zero {E : Submodule B B} (hE : IsDenseLeftIdeal E)
    {q : MaxLeftQuotientRing B} (h : ∀ e ∈ E, ofRing e * q = 0) : q = 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective q
  refine mk_eq_mk.2 ⟨E ⊓ g.dom, hE.inf g.dense, fun x hx => ?_⟩
  have h1 := h x hx.1
  rw [ofRing_mul_mk g hx.2, ← map_zero ofRing] at h1
  exact ofRing_injective h1

/-- **Johnson–Utumi, regularity** (Goodearl, *Nonsingular Rings and Modules*, 2.31, p. 60): the
maximal left quotient ring of a left nonsingular ring is von Neumann regular. -/
theorem isVonNeumannRegular (hns : IsLeftNonsingular B) :
    IsVonNeumannRegular (MaxLeftQuotientRing B) := by
  classical
  intro q
  obtain ⟨f, rfl⟩ := mk_surjective q
  -- `K = ker f`, `L` a complement, `D' = dom f ⊓ L`.
  let K : Submodule B B := f.comapDom ⊥
  obtain ⟨L, hKL, hKLess⟩ := exists_disjoint_sup_essential K
  let D' : Submodule B B := f.dom ⊓ L
  -- the image `M = f(D')`
  let M : Submodule B B :=
    { carrier := {y | ∃ x ∈ D', f.toFun x = y}
      zero_mem' := ⟨0, D'.zero_mem, f.map_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x + x', D'.add_mem hx hx', f.map_add' x hx.1 x' hx'.1⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨r * x, D'.smul_mem r hx, f.map_mul' r x hx.1⟩ }
  obtain ⟨N, hMN, hMNess⟩ := exists_disjoint_sup_essential M
  -- uniqueness of the `D'`-component
  have uniq : ∀ x ∈ D', ∀ x' ∈ D', ∀ y : B, y - f.toFun x ∈ N → y - f.toFun x' ∈ N →
      x = x' := by
    intro x hx x' hx' y hy hy'
    have hsub : f.toFun (x - x') = (y - f.toFun x') - (y - f.toFun x) := by
      rw [f.map_sub hx.1 hx'.1]; abel
    have h0 : f.toFun (x - x') = 0 :=
      Submodule.disjoint_def.1 hMN _ ⟨x - x', D'.sub_mem hx hx', rfl⟩
        (hsub ▸ N.sub_mem hy' hy)
    have hK : x - x' ∈ K := ⟨f.dom.sub_mem hx.1 hx'.1, by simpa using h0⟩
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hKL _ hK (L.sub_mem hx.2 hx'.2))
  have hdec : ∀ y ∈ M ⊔ N, ∃ x, x ∈ D' ∧ y - f.toFun x ∈ N := by
    intro y hy
    obtain ⟨m, ⟨x, hx, rfl⟩, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨x, hx, by simpa using hn⟩
  let gF : B → B := fun y => if h : ∃ x, x ∈ D' ∧ y - f.toFun x ∈ N then h.choose else 0
  have gspec : ∀ y ∈ M ⊔ N, gF y ∈ D' ∧ y - f.toFun (gF y) ∈ N := by
    intro y hy
    have h := hdec y hy
    simp only [gF, h, ↓reduceDIte]
    exact h.choose_spec
  have geq : ∀ y ∈ M ⊔ N, ∀ x ∈ D', y - f.toFun x ∈ N → gF y = x := fun y hy x hx hyx =>
    uniq _ (gspec y hy).1 x hx y (gspec y hy).2 hyx
  let g : DenseHom B :=
    { dom := M ⊔ N
      dense := isDenseLeftIdeal_of_isEssential hns hMNess
      toFun := gF
      map_add' := by
        intro y hy y' hy'
        refine geq _ ((M ⊔ N).add_mem hy hy') _ (D'.add_mem (gspec y hy).1 (gspec y' hy').1) ?_
        rw [f.map_add' _ (gspec y hy).1.1 _ (gspec y' hy').1.1]
        convert N.add_mem (gspec y hy).2 (gspec y' hy').2 using 1
        abel
      map_mul' := by
        intro r y hy
        refine geq _ ((M ⊔ N).smul_mem r hy) _ (D'.smul_mem r (gspec y hy).1) ?_
        rw [smul_eq_mul, f.map_mul' r _ (gspec y hy).1.1, ← mul_sub]
        exact N.smul_mem r (gspec y hy).2 }
  refine ⟨mk g, ?_⟩
  change mk f = mk ((f.comp g).comp f)
  -- `f g f = f` on the essential left ideal `K ⊔ D'`
  have hEess : IsEssential (K ⊔ D') := by
    refine IsEssential.mono ?_ (essential_inf hKLess f.dense.isEssential)
    rintro z ⟨hzKL, hzD⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.1 hzKL
    have hlD : l ∈ f.dom := by simpa using f.dom.sub_mem hzD hk.1
    exact Submodule.mem_sup.2 ⟨k, hk, l, ⟨hlD, hl⟩, rfl⟩
  refine mk_eq_mk.2 ⟨K ⊔ D', isDenseLeftIdeal_of_isEssential hns hEess, fun x hx => ?_⟩
  obtain ⟨k, hk, d, hd, rfl⟩ := Submodule.mem_sup.1 hx
  have hfk : f.toFun k = 0 := by simpa using hk.2
  have hfx : f.toFun (k + d) = f.toFun d := by
    rw [f.map_add' k hk.1 d hd.1, hfk, zero_add]
  have hgd : gF (f.toFun d) = d :=
    geq _ (Submodule.mem_sup_left ⟨d, hd, rfl⟩) d hd (by simp)
  change f.toFun (k + d) = f.toFun (gF (f.toFun (k + d)))
  rw [hfx, hgd]

/-- **Johnson–Utumi, self-injectivity** (Goodearl, *Nonsingular Rings and Modules*, 2.31,
p. 60): the maximal left quotient ring of a left nonsingular ring is left self-injective.
Proof by Baer's criterion, see the module docstring. -/
theorem injective (hns : IsLeftNonsingular B) :
    Module.Injective (MaxLeftQuotientRing B) (MaxLeftQuotientRing B) := by
  classical
  refine Module.Baer.injective fun I φ => ?_
  -- `ψ b = φ(b)` for `b ∈ B ∩ I`
  let ψ : B → MaxLeftQuotientRing B := fun b => if h : ofRing b ∈ I then φ ⟨_, h⟩ else 0
  have ψ_add : ∀ x y, ofRing x ∈ I → ofRing y ∈ I → ψ (x + y) = ψ x + ψ y := by
    intro x y hx hy
    have hxy : ofRing (x + y) ∈ I := by rw [map_add]; exact I.add_mem hx hy
    have e : (⟨ofRing (x + y), hxy⟩ : I) = ⟨ofRing x, hx⟩ + ⟨ofRing y, hy⟩ :=
      Subtype.ext (map_add ofRing x y)
    simp only [ψ, hx, hy, hxy, ↓reduceDIte, e, φ.map_add]
  have ψ_mul : ∀ r x, ofRing x ∈ I → ψ (r * x) = ofRing r * ψ x := by
    intro r x hx
    have hrx : ofRing (r * x) ∈ I := by rw [map_mul]; exact I.smul_mem _ hx
    have e : (⟨ofRing (r * x), hrx⟩ : I) = ofRing r • ⟨ofRing x, hx⟩ :=
      Subtype.ext (map_mul ofRing r x)
    simp only [ψ, hx, hrx, ↓reduceDIte, e, φ.map_smul, smul_eq_mul]
  let I₁ : Submodule B B :=
    { carrier := {b | ofRing b ∈ I ∧ ψ b ∈ Set.range ofRing}
      zero_mem' := ⟨by simp, 0, by
        have h0 : ofRing (0 : B) ∈ I := by simp
        have h := ψ_mul 0 0 h0
        rw [zero_mul, map_zero, zero_mul] at h
        rw [map_zero, h]⟩
      add_mem' := by
        rintro x y ⟨hx, c, hc⟩ ⟨hy, d, hd⟩
        refine ⟨by rw [map_add]; exact I.add_mem hx hy, c + d, ?_⟩
        rw [ψ_add x y hx hy, map_add, hc, hd]
      smul_mem' := by
        rintro r x ⟨hx, c, hc⟩
        refine ⟨by rw [smul_eq_mul, map_mul]; exact I.smul_mem _ hx, r * c, ?_⟩
        rw [smul_eq_mul, ψ_mul r x hx, map_mul, hc] }
  let val : B → B := fun b => if h : ψ b ∈ Set.range ofRing then h.choose else 0
  have val_spec : ∀ b ∈ I₁, ofRing (val b) = ψ b := by
    intro b hb
    simp only [val, hb.2, ↓reduceDIte]
    exact hb.2.choose_spec
  have val_add : ∀ x ∈ I₁, ∀ y ∈ I₁, val (x + y) = val x + val y := by
    intro x hx y hy
    apply ofRing_injective
    rw [val_spec _ (I₁.add_mem hx hy), map_add, val_spec x hx, val_spec y hy, ψ_add x y hx.1 hy.1]
  have val_mul : ∀ r, ∀ x ∈ I₁, val (r * x) = r * val x := by
    intro r x hx
    apply ofRing_injective
    rw [val_spec (r * x) (I₁.smul_mem r hx), map_mul, val_spec x hx, ψ_mul r x hx.1]
  obtain ⟨C, hIC, hICess⟩ := exists_disjoint_sup_essential I₁
  have uniq : ∀ x ∈ I₁, ∀ x' ∈ I₁, ∀ y : B, y - x ∈ C → y - x' ∈ C → x = x' := by
    intro x hx x' hx' y hy hy'
    refine sub_eq_zero.1 (Submodule.disjoint_def.1 hIC _ (I₁.sub_mem hx hx') ?_)
    convert C.sub_mem hy' hy using 1
    abel
  let pr : B → B := fun y => if h : ∃ x, x ∈ I₁ ∧ y - x ∈ C then h.choose else 0
  have prspec : ∀ y ∈ I₁ ⊔ C, pr y ∈ I₁ ∧ y - pr y ∈ C := by
    intro y hy
    have h : ∃ x, x ∈ I₁ ∧ y - x ∈ C := by
      obtain ⟨x, hx, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
      exact ⟨x, hx, by simpa using hc⟩
    simp only [pr, h, ↓reduceDIte]
    exact h.choose_spec
  have preq : ∀ y ∈ I₁ ⊔ C, ∀ x ∈ I₁, y - x ∈ C → pr y = x := fun y hy x hx hyx =>
    uniq _ (prspec y hy).1 x hx y (prspec y hy).2 hyx
  let f : DenseHom B :=
    { dom := I₁ ⊔ C
      dense := isDenseLeftIdeal_of_isEssential hns hICess
      toFun := fun y => val (pr y)
      map_add' := by
        intro y hy y' hy'
        have h := preq _ ((I₁ ⊔ C).add_mem hy hy') _
          (I₁.add_mem (prspec y hy).1 (prspec y' hy').1)
          (by convert C.add_mem (prspec y hy).2 (prspec y' hy').2 using 1; abel)
        simp only [h, val_add _ (prspec y hy).1 _ (prspec y' hy').1]
      map_mul' := by
        intro r y hy
        have h := preq _ ((I₁ ⊔ C).smul_mem r hy) _ (I₁.smul_mem r (prspec y hy).1)
          (by rw [smul_eq_mul, smul_eq_mul, ← mul_sub]; exact C.smul_mem r (prspec y hy).2)
        simp only [smul_eq_mul] at h
        simp only [h, val_mul r _ (prspec y hy).1] }
  -- Step 1: on `I₁`, `φ(b) = b q`.
  have step1 : ∀ b ∈ I₁, ψ b = ofRing b * mk f := by
    intro b hb
    rw [ofRing_mul_mk f (Submodule.mem_sup_left hb)]
    change ψ b = ofRing (val (pr b))
    rw [preq b (Submodule.mem_sup_left hb) b hb (by simp), val_spec b hb]
  refine ⟨LinearMap.toSpanSingleton _ _ (mk f), fun a ha => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, eq_comm, ← sub_eq_zero]
  obtain ⟨h, rfl⟩ := mk_surjective a
  obtain ⟨k, hk⟩ := mk_surjective (φ ⟨mk h, ha⟩)
  refine eq_zero_of_forall_ofRing_mul_eq_zero (h.dense.inf k.dense) fun e he => ?_
  have hmem : ofRing e * mk h ∈ I := I.smul_mem _ ha
  have hφe : φ ⟨ofRing e * mk h, hmem⟩ = ofRing e * φ ⟨mk h, ha⟩ := by
    have he' : (⟨ofRing e * mk h, hmem⟩ : I) = ofRing e • ⟨mk h, ha⟩ := rfl
    rw [he', φ.map_smul, smul_eq_mul]
  have hhe : ofRing (h.toFun e) ∈ I := by rw [← ofRing_mul_mk h he.1]; exact hmem
  have hψ : ψ (h.toFun e) = ofRing e * φ ⟨mk h, ha⟩ := by
    simp only [ψ, hhe, ↓reduceDIte]
    rw [← hφe]
    congr 1
    exact Subtype.ext (ofRing_mul_mk h he.1).symm
  have hI₁ : h.toFun e ∈ I₁ := ⟨hhe, k.toFun e, by rw [hψ, ← hk, ofRing_mul_mk k he.2]⟩
  rw [mul_sub, ← hψ, step1 _ hI₁, ← mul_assoc, ofRing_mul_mk h he.1, sub_self]

/-- A nonzero element of `Qˡ_max(B)` is brought to a nonzero element of `B` by some `d ∈ B`. -/
theorem exists_ofRing_mul_eq_ne_zero {q : MaxLeftQuotientRing B} (hq : q ≠ 0) :
    ∃ d b : B, ofRing d * q = ofRing b ∧ b ≠ 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective q
  by_contra h
  push Not at h
  refine hq (eq_zero_of_forall_ofRing_mul_eq_zero g.dense fun e he => ?_)
  rw [ofRing_mul_mk g he, h e (g.toFun e) (ofRing_mul_mk g he), map_zero]

/-- **Primeness passes to `Qˡ_max`** (no nonsingularity needed): if `q Q q' = 0` with
`q, q' ≠ 0`, pull both back into `B` as `d q = b`, `d' q' = b'`; then `b B b' ⊆ d (q Q q') = 0`. -/
theorem prime_of_prime (hB : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    {q q' : MaxLeftQuotientRing B} (h : ∀ r, q * r * q' = 0) : q = 0 ∨ q' = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨d, b, hdb, hb⟩ := exists_ofRing_mul_eq_ne_zero hne.1
  obtain ⟨d', b', hdb', hb'⟩ := exists_ofRing_mul_eq_ne_zero hne.2
  refine (hB b b' fun r => ofRing_injective ?_).elim hb hb'
  rw [map_mul, map_mul, ← hdb, ← hdb', map_zero]
  calc ofRing d * q * ofRing r * (ofRing d' * q')
      = ofRing d * (q * (ofRing r * ofRing d') * q') := by simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero]

section LinearMap

/-- Over a left nonsingular ring, every `B`-linear map `θ : L → B` on a left ideal is right
multiplication by some `δ ∈ Qˡ_max(B)`: extend by `0` on a complement `C` (`L ⊕ C` is essential,
hence dense). -/
theorem exists_mul_eq_of_linearMap (hns : IsLeftNonsingular B) (L : Submodule B B)
    (θ : L →ₗ[B] B) : ∃ δ : MaxLeftQuotientRing B, ∀ z : L, ofRing (z : B) * δ = ofRing (θ z) := by
  classical
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  let f₁ : B →ₗ.[B] B := ⟨L, θ⟩
  let f₂ : B →ₗ.[B] B := ⟨C, 0⟩
  have hagree : ∀ (x : f₁.domain) (y : f₂.domain), (x : B) = y → f₁ x = f₂ y := by
    intro x y hxy
    have hm : (x : B) ∈ L ⊓ C := ⟨x.property, hxy ▸ y.property⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hm
    have hx0 : x = 0 := Subtype.ext hm
    rw [hx0]
    exact map_zero θ
  set F := f₁.sup f₂ hagree
  have hdom : F.domain = L ⊔ C := LinearPMap.domain_sup _ _ _
  have hD : IsDenseLeftIdeal F.domain := hdom ▸ isDenseLeftIdeal_of_isEssential hns hess
  refine ⟨mk (DenseHom.ofLinearMap F.domain hD F.toFun), fun z => ?_⟩
  have hz : (z : B) ∈ F.domain := hdom ▸ Submodule.mem_sup_left z.property
  rw [ofRing_mul_mk _ hz]
  congr 1
  change (if h : (z : B) ∈ F.domain then F.toFun ⟨z, h⟩ else 0) = θ z
  rw [dite_eq_left_of_eq_true (eq_true hz)]
  exact (LinearPMap.sup_apply hagree z 0 ⟨z, hz⟩ (by simp)).trans (by simp [f₁, f₂])

end LinearMap

end MaxLeftQuotientRing

end DartLean
