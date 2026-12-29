/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.Topology.Algebra.Module.Cardinality
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicHodge.PeriodRings.CpIntegers

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Tilt of O_C, A_inf, theta, epsilon, xi, mu, actions; tilt is algebraically closed. -/

@[expose] public section

namespace GRH

noncomputable section

attribute [-simp] IsUnit.dvd pow_left_inj₀ map_smul


open MulSemiringAction Polynomial PreTilt IsOfFinOrder nonZeroDivisors WittVector Perfection
  NeZero Ideal.Quotient Fact ZMod ValuationRing Cardinal Complex IsPrimitiveRoot

lemma mk_complex_eq_mk_padicAlgCl {p} [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := by
  rw [mk_complex]
  apply (continuum_le_cardinal_of_module ℚ_[p] _).antisymm
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans ?_
  apply max_le
  · have onto : Function.Surjective (Padic.mk (p := p)) := by
      intro x
      exact Quotient.inductionOn x (fun y ↦ ⟨y, rfl⟩)
    have sequenceBound : #(PadicSeq p) ≤ #(ℕ → ℚ) :=
      Cardinal.mk_le_of_injective (f := fun s : PadicSeq p ↦ (s : ℕ → ℚ)) fun s t h ↦ by
        ext n
        exact congrFun h n
    exact (Cardinal.mk_le_of_surjective onto).trans (sequenceBound.trans (by simp))
  · exact aleph0_le_continuum

variable {p} [ThePrime p]

/-- The monoid ℕ × G_p, with G_p the absolute Galois group of Q_p; on the period rings with a
Frobenius φ, the pair (n, g) acts as φ^n g. -/
abbrev FrobGal := Multiplicative ℕ × Gp p

/-- The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring of integers of
C_p. -/
@[instance_reducible] def OFlat := PreTilt OC p
deriving CommRing, CharP _ p, PerfectRing _ p, IsDomain, ValuationRing

/-- The ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring of integers of C_p. -/
abbrev Ainf := WittVector p OFlat

/-- The fraction field C^♭ of the tilt O^♭ of the ring of integers of C_p. -/
@[instance_reducible] def CFlat := FractionRing OFlat
deriving Field, Algebra OFlat, IsFractionRing OFlat, FaithfulSMul OFlat, CharP _ p

/-- The ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of O^♭. -/
@[instance_reducible] def WittCFlat := WittVector p CFlat deriving CommRing, IsDomain

/-- Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p, sending the
Teichmüller lift [x] to x^♯. -/
abbrev theta : Ainf →+* OC := fontaineTheta ..

@[simp] lemma theta_teichmuller x : theta (teichmuller p x) = x.untilt :=
  fontaineTheta_teichmuller x

instance {G} [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (Multiplicative G) p :=
  ⟨mod_cast @MulAction.bijective₀ ℚ≥0 G _ _ p out⟩

/-- Every homomorphism a from the additive group ℚ to the multiplicative monoid of C_p with a(1)
= 1 lifts to the tilt: some homomorphism χ: ℚ → O^♭ has χ(s)^♯ = a(s) for all s. -/
lemma exists_tilt_lift_of_character (a : Multiplicative ℚ →* ℂ_[p]) (k : a (.ofAdd 1) = 1) : ∃ χ : _
  →* OFlat, ∀ s, (χ s).untilt = a s := ⟨.comp (mapMonoidHom ..) (liftMonoidHom _ _ _ (a.codRestrict
  _ fun s ↦ mem_OC.2 (of_pow (by simp [← map_pow, show s ^ s.toAdd.den = .ofAdd 1 ^ s.num by aesop,
  k]) s.toAdd.den_nz).norm_eq_one.le)), fun _ ↦ by
    erw [teichmuller₀_mapMonoidHom_idealQuotientMk]; simp⟩

/-- The map s ↦ ε^s: a chosen homomorphism from ℚ to the multiplicative monoid of O^♭ with
(ε^s)^♯ a primitive root of unity of order the denominator of s. -/
def epsPow :=
  (exists_tilt_lift_of_character ⟨⟨(algebraMap _ _ <| (IsAlgClosed.ringEquiv_of_equiv_of_charZero
  (mk_complex ▸ cantor _) (Quotient.exact (@mk_complex_eq_mk_padicAlgCl p _))).some <|
  exp <| 2 * Real.pi * I * ·.toAdd), by simp⟩, by simp [mul_add, exp_add]⟩ (by simp)).choose

/-- For every rational number s, the untilt (ε^s)^♯ of the element ε^s of O^♭ (`epsPow`)
is a primitive root of unity of order the denominator of s. -/
lemma isPrimitiveRoot_untilt_epsPow s : IsPrimitiveRoot (epsPow s).untilt s.toAdd.den := by
  erw [← coe_submonoidClass_iff, (exists_tilt_lift_of_character ..).choose_spec] <;>
    simp [map_of_injective, RingHom.injective, EquivLike.injective, isPrimitiveRoot_exp_rat]

/-- A chosen element e of O^♭ with (e^p)^♯ = 1 and e^♯ ≠ 1; it is ε^{1/p} for a compatible
system ε = (1, ζ_p, ζ_{p²}, …). -/
def epsRoot := epsPow (.ofAdd p⁻¹)

/-- The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭, defined as the p-th power of the chosen element
ε^{1/p}. -/
def epsTilt := epsRoot ^ p

@[simp] lemma epsPow_one : epsPow (.ofAdd 1) = epsTilt := by simp [epsTilt, epsRoot, ← map_pow,
  ← ofAdd_nsmul]

/-- The element ε = (1, ζ_p, ζ_{p²}, …) of O^♭ has untilt ε^♯ = 1. -/
@[simp] lemma untilt_epsTilt :
  epsTilt.untilt = 1 := by simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd 1)

/-- The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the Teichmüller lift. -/
def tau : Ainf := teichmuller p epsRoot - 1

/-- The element μ = [ε] − 1 of A_inf, where the brackets denote the Teichmüller lift. -/
def mu : Ainf := teichmuller p epsTilt - 1

/-- The element ξ of A_inf equal to the sum of [ε^{1/p}]^i for 0 ≤ i < p, so that ξτ = μ. -/
def xi : Ainf := ∑ i ∈ .range p, teichmuller p epsRoot ^ i

/-- In A_inf one has ξτ = μ, where τ = [ε^{1/p}] − 1 and μ = [ε] − 1. -/
lemma xi_mul_tau : xi * tau = mu := by erw [geom_sum_mul, mu, map_pow]

/-- Every monic polynomial of positive degree over O^♭, the tilt of the ring of integers of C_p,
has a root in O^♭. -/
lemma OFlat.isAIC : IsAIC OFlat := ⟨fun f hf h ↦ by
  have K n w {d} : ∀ b {g}, IsMonicOfDegree g d → ∃ a : OFlat, ((d, a) = (0, b) ∨ g.IsRoot (a.coeff
      n)) ∧ g.eval (w.coeff n) ∣ (w - a).coeff n ^ d := d.rec (by simp) fun _ ih _ g ⟨k, m⟩ ↦ by
    obtain ⟨b : OFlat, q, rfl⟩ := by
      simpa [(coeff_surjective ((IsAIC.of_surjective mk_surjective).exists_pow_eq p) n).exists,
        ↓← dvd_iff_isRoot, k] using (IsAIC.of_surjective mk_surjective).exists_root g m
    obtain ⟨a, ha, e⟩ := ih b ((isMonicOfDegree_X_sub_one _).of_mul_left ⟨by omega, m⟩)
    have product (z : OFlat) :
        ((X - C (Perfection.coeff (ModP OC p) p n b)) * q).eval (z.coeff n) =
          (z - b).coeff n * q.eval (z.coeff n) := by
      rw [eval_mul, eval_sub, eval_X, eval_C, _root_.map_sub]
      rfl
    rcases dvd_total (w - a) (w - b) with t | t
    · refine ⟨b, Or.inr ?_, ?_⟩
      · rw [IsRoot.def, product]
        simp
      · rw [product, pow_succ']
        exact mul_dvd_mul dvd_rfl (e.trans (pow_dvd_pow_of_dvd (map_dvd (PreTilt.coeff n) t) _))
    · refine ⟨a, Or.inr ?_, ?_⟩
      · rw [IsRoot.def, product]
        rcases ha with h | h
        · rw [(Prod.mk.inj h).2]
          simp
        · rw [IsRoot.def.mp h, mul_zero]
      · rw [product, pow_succ']
        exact mul_dvd_mul (map_dvd (PreTilt.coeff n) t) e
  have nearbyRoot (n : ℕ) (w : OFlat) :
      ∃ a : OFlat, (f.eval a).coeff n = 0 ∧
        (f.eval w).coeff n ∣ (w - a).coeff n ^ f.natDegree := by
    obtain ⟨a, ha, divides⟩ := K n w 0 ⟨rfl, hf.map (coeff n)⟩
    have root : (f.map (PreTilt.coeff n)).IsRoot (a.coeff n) :=
      ha.resolve_left fun e ↦ h.ne' (by simpa [hf.natDegree_map] using (Prod.mk.inj e).1)
    refine ⟨a, ?_, ?_⟩
    · rw [← eval₂_hom, ← eval_map]
      exact root.eq_zero
    · rw [← eval₂_hom, ← eval_map]
      simpa only [hf.natDegree_map] using divides
  choose a vanishes divides using nearbyRoot
  let sequence : ℕ → OFlat := Nat.rec 0 a
  have next (m : ℕ) : sequence (m + 1) = a m (sequence m) := rfl
  have rootAt (m : ℕ) : (f.eval (sequence (m + 1))).coeff m = 0 := by
    rw [next, vanishes]
  have differenceAt (m : ℕ) :
      (f.eval (sequence m)).coeff m ∣
        (sequence m - sequence (m + 1)).coeff m ^ f.natDegree := by
    rw [next]
    exact divides m (sequence m)
  set d := f.natDegree
  have stable (n : ℕ) : (sequence (n + d + 1) - sequence (n + d + 2)).coeff n = 0 := by
    let difference : OFlat := sequence (n + d + 1) - sequence (n + d + 2)
    refine zero_dvd_iff.mp ?_
    calc
      0 = (f.eval (sequence (n + d + 1))).coeff (n + d + 1) ^ p := by
        rw [PreTilt.coeff_pow_p, rootAt]
      _ ∣ (difference.coeff (n + d + 1) ^ d) ^ p :=
        pow_dvd_pow_of_dvd (differenceAt (n + d + 1)) p
      _ ∣ (difference.coeff (n + d + 1) ^ p ^ d) ^ p := by grw [← Nat.lt_pow_self out]
      _ = difference.coeff n := by
        rw [← pow_mul, ← pow_succ, add_assoc]
        exact coeffMonoidHom_pow_p_pow' difference n (d + 1)
  have compatible (n : ℕ) :
      (sequence (n + 1 + d + 1)).coeff (n + 1) ^ p = (sequence (n + d + 1)).coeff n := by
    rw [PreTilt.coeff_pow_p, add_right_comm n 1, eq_comm, ← sub_eq_zero, ← map_sub, stable]
  let root : OFlat := ⟨fun n ↦ (sequence (n + d + 1)).coeff n, compatible⟩
  refine ⟨root, ext fun n ↦ ?_⟩
  calc
    (f.eval root).coeff n = (f.eval (sequence (n + d + 1))).coeff n := by
      rw [← eval₂_hom]
      rw [show root.coeff n = (sequence (n + d + 1)).coeff n from rfl, eval₂_hom]
    _ = (f.eval (sequence (n + d + 1))).coeff (n + d) ^ p ^ d :=
      (coeffMonoidHom_pow_p_pow' _ n d).symm
    _ = (0 : OFlat).coeff n := by simp [rootAt, NeZero.ne p]⟩

variable {A R N S} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R] [CharP R p]
  [CommRing S] {M} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-- For a ring A with an action of ℕ × G_p, the ring endomorphism given by the generator of ℕ
paired with the identity of G_p, the Frobenius φ. -/
def frobEnd := toRingHom FrobGal A (.ofAdd 1, 1)

/-- `W(R)` is a `ℤ_p = W(𝔽_p)`-algebra for every ring `R` of characteristic `p`. -/
instance padicIntWittVectorAlgebra : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (castHom dvd_rfl R)).comp (equiv p).symm).toAlgebra

/-- `W(S)` is a `W(A)`-algebra for every `A`-algebra `S`. -/
instance (priority := low) wittVectorAlgebra [Algebra A S] :
    Algebra (WittVector p A) (WittVector p S) :=
  (WittVector.map (algebraMap ..)).toAlgebra

/-- Frobenius and `G_p` act on `O^♭`. -/
instance actOFlat : MulSemiringAction FrobGal OFlat := by
  apply actionOfHoms _ fun m ↦ (iterateFrobenius _ p m.1.toAdd).comp (tiltMap (toRingHom _ _ m.2))
  · simp only [Prod.fst_one, toAdd_one, iterateFrobenius_zero, Prod.snd_one,
      RingHomCompTriple.comp_eq, RingHom.ext_iff, RingHom.coe_one, id_eq]
    convert tiltMap_id
    aesop (add simp mul_smul)
  · simp only [Prod.fst_mul, toAdd_mul, Prod.snd_mul, RingHom.ext_iff, RingHom.coe_comp,
      Function.comp_apply, iterateFrobenius_def, pow_add, pow_mul', RingHom.coe_mul, map_pow,
      ← tiltMap_comp, Prod.forall, Multiplicative.forall, toAdd_ofAdd]
    intro leftIndex left rightIndex right x
    have composed : toRingHom (Gp p) OC (left * right) =
        (toRingHom (Gp p) OC left).comp (toRingHom (Gp p) OC right) := by
      exact RingHom.ext (mul_smul left right)
    rw [composed, ← pow_mul, ← pow_mul, mul_comm (p ^ rightIndex)]

instance (priority := 100) FrobGal.galAct : MulSemiringAction (Gp p) A :=
  compHom (M := FrobGal) _ (.inr ..)

@[instance 100] lemma FrobGal.smulCommClass_gal [SMulCommClass FrobGal N A] :
  SMulCommClass (Gp p) N A := SMul.comp.smulCommClass _

@[local simp] lemma FrobGal.smul_def (x : A) : (Multiplicative.ofAdd n, g) • x =
  frobEnd^[n] (g • x) := by erw [smul_iterate_apply, smul_smul]; congr <;> simp

@[simp] lemma smul_frobEnd (x : A) : g • frobEnd x = frobEnd (g • x) := by erw [smul_smul]; simp

/-- For n and x in O^♭, the element (x^{1/p^n})^♯ of the ring of integers of C_p, the untilt of
the p^n-th root of x. -/
def OFlat.untiltRoot := untilt ((frobeniusEquiv _ p).symm^[n] x)

lemma OFlat.mk_untiltRoot : ↑(untiltRoot n x) = x.coeff n := by simp [untiltRoot]

open algebraMap

lemma wittVector_map_algebraMap [CharP S p] (f : R →+* S) (a : ℤ_[p]) : map (p := p) f a =
  algebraMap _ _ a := congr(map $((f.comp _).ext_zmod _) _)

instance [MulSemiringAction M R] : SMulCommClass M ℤ_[p] (WittVector p R) :=
  ⟨fun m ↦ map_smul ({ toRingHom := WittVector.map (MulSemiringAction.toRingHom M R m)
                       commutes' := wittVector_map_algebraMap _ } : _ →ₐ[ℤ_[p]] WittVector p R)⟩

instance [MulSemiringAction M Ainf] [MulSemiringAction M S] [Algebra ℤ_[p] S] [Algebra Ainf S]
    [IsScalarTower ℤ_[p] Ainf S] [SMulCommClass M ℤ_[p] Ainf] [SMulDistribClass M Ainf S] :
    SMulCommClass M ℤ_[p] S := ⟨by simp [← algebraMap_smul Ainf, smul_distrib_smul]⟩

instance [CharP S p] [Algebra R S] : IsScalarTower ℤ_[p] (WittVector p R) (WittVector p S) :=
  .of_algHom { toRingHom := _, commutes' := wittVector_map_algebraMap _ }

lemma OFlat.frobEnd_apply : frobEnd x = x ^ p := (pow_mul ..).trans congr($(one_smul FrobGal x) ^ p)

variable {G} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

instance [SMul S A] [SMulDistribClass FrobGal S A] : SMulDistribClass (Gp p) S A :=
  ⟨(smul_distrib_smul <| (1, ·) ·)⟩

@[simp] lemma frobEnd_algebraMap [Algebra S A] [SMulDistribClass FrobGal S A] (x : S) :
    frobEnd (x : A) = frobEnd x := smul_algebraMap_eq_algebraMap_smul ..

instance : MulSemiringAction G CFlat := IsFractionRing.mulSemiringAction _ OFlat _

deriving instance Algebra ℤ_[p], Algebra Ainf, IsScalarTower ℤ_[p] Ainf,
  MulSemiringAction G, SMulCommClass G ℤ_[p] for @WittCFlat p _

instance : SMulDistribClass G Ainf WittCFlat := smulDistribClass_of_tower fun _ : Ainf ↦ ext fun _ ↦
  smul_algebraMap_eq_algebraMap_smul ..

instance : CharP (IsLocalRing.ResidueField OFlat) p := .of_ringHom_of_ne_zero (mk _) _ out

instance : IsAlgClosed CFlat := (OFlat.isAIC.of_isLocalization _⁰).isAlgClosed

end

end GRH
