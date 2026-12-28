/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrI
public import LeanPool.MandelbrotLocalConnectivity.LitRenH
public import LeanPool.MandelbrotLocalConnectivity.McLG
public import LeanPool.MandelbrotLocalConnectivity.RenormCopy
public import LeanPool.MandelbrotLocalConnectivity.StrF

/-! # Construction of the tuning data: the interfaces

Plan: `notes-review/TuningConstruct-plan.md`. Every `def … : Prop` is a package (not an accepted
hypothesis of the top theorem). All that `Tn.dht` (`DHT`, MLC/PbTop.lean) needs are proved, in
files of their own.
Proved here: the packages give the tuning theorem (`dht_of`), and the closed-open argument for
injectivity (`uniq_of`, `closed_of`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
noncomputable section
namespace MLC.Tun
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open NoWanderingDomains

/-- A characteristic orbit portrait in the Böttcher parameter coordinate. -/
abbrev Po (n : ℕ) (t t' : ℝ) (r : ℂ) : Prop := Portrait Btt.Phi n t t' r
/-- The Mandelbrot copy delimited by the characteristic portrait. -/
abbrev Co (n : ℕ) (t t' : ℝ) (r : ℂ) : Set ℂ := copyM Btt.Phi Btt.Rb n t t' r
/-- The root parameter of the main cardioid as an element of the Mandelbrot set. -/
def q4 : M := ⟨1 / 4, quarter_mem_M⟩

/--
the little filled Julia set, without a choice (`McL.mcM71`: all restrictions give the same)
-/
def Kn (c : ℂ) (n : ℕ) : Set ℂ :=
  {z |
    ∃ U V,
      QL (f c)^[n] U V ∧
        (0 : ℂ) ∈ Kf (f c)^[n] U ∧ IsConnected (Kf (f c)^[n] U) ∧ z ∈ Kf (f c)^[n] U}

/-- `f_c^n` has a quadratic-like restriction of class `y` -/
def HRes (c : ℂ) (n : ℕ) (y : M) : Prop := ∃ U V, QL (f c)^[n] U V ∧ Cls y (f c)^[n] U

/-- the result of the tuning theorem for one portrait -/
structure Tuned (n : ℕ) (t t' : ℝ) (r : ℂ) (τ : M → M) : Prop where
  cont : Continuous τ
  inj : Function.Injective τ
  img : Subtype.val '' range τ = Co n t t' r
  root : ((τ q4 : M) : ℂ) = r
  cls : ∀ y : M, (y ≠ q4 ∨ ¬ SameOrb t t') → HRes (τ y : M) n y

/-- The existence of a tuning map for every characteristic portrait. -/
def DHT : Prop := ∀ n t t' r, Po n t t' r → ∃ τ, Tuned n t t' r τ

/-! packages -/
/-- The quadratic-like return and marked repelling point away from the copy root. -/
def ResOff : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ c ∈ Co n t t' r,
        c ≠ r →
          ∃ U V β,
            QL (f c)^[n] U V ∧
              (0 : ℂ) ∈ Kf (f c)^[n] U ∧
                IsConnected (Kf (f c)^[n] U) ∧
                  β ∈ Kf (f c)^[n] U ∧
                    (f c)^[n] β = β ∧
                      1 < ‖deriv (f c)^[n] β‖ ∧
                        IsConnected (Kf (f c)^[n] U \ { β }) ∧
                          (¬SameOrb t t' → Dis c n U) ∧ (SameOrb t t' → Bet c n U β)

/-- The quadratic-like return of class one quarter at a primitive copy root. -/
def ResRoot : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ¬SameOrb t t' → ∃ U V, QL (f r)^[n] U V ∧ Cls (1 / 4) (f r)^[n] U ∧ Dis r n U

/-- Compactness of the copy associated with each characteristic portrait. -/
def CoCompact : Prop := ∀ n t t' r, Po n t t' r → IsCompact (Co n t t' r)

/-- Persistence of a quadratic-like restriction on nearby parameters. -/
def Persist : Prop :=
  ∀ (c : ℂ) (n : ℕ) (U V : Set ℂ),
    0 < n →
      QL (f c)^[n] U V →
        (0 : ℂ) ∈ Kf (f c)^[n] U →
          IsConnected (Kf (f c)^[n] U) →
            ∃ (U' V' : Set ℂ) (W : ℂ → Set ℂ),
              U' ⊆ U ∧
                QL (f c)^[n] U' V' ∧
                  (∀ᶠ b in 𝓝 c, QL (f b)^[n] (W b) V') ∧
                    (∀ C ⊆ U', IsCompact C → ∀ᶠ b in 𝓝 c, C ⊆ W b) ∧
                      ∀ O, IsOpen O → closure U' ⊆ O → ∀ᶠ b in 𝓝 c, W b ⊆ O

/-- the little set is upper semicontinuous at the points of the copy other than the root -/
def Semi : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ c ∈ Co n t t' r,
        c ≠ r → ∀ O, IsOpen O → Kn c n ⊆ O → ∀ᶠ b in 𝓝[Co n t t' r] c, Kn b n ⊆ O

/-- primitive and satellite roots -/
def RootLimit : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ (c : ℕ → ℂ) (y : ℕ → M),
        (∀ k, c k ∈ Co n t t' r ∧ c k ≠ r ∧ HRes (c k) n (y k)) →
          Tendsto c atTop (𝓝 r) → Tendsto y atTop (𝓝 q4)

/--
the full inequality; `Btt`-free form for a fixed point of `f_c^l` with combinatorial rotation
number `a/q`
-/
def YocIneq : Prop :=
  ∀ (c z : ℂ) (l q : ℕ) (a : ℕ),
    c ∈ M →
      0 < l →
        0 < q →
          a.Coprime q →
            (f c)^[l] z = z →
              1 < ‖deriv (f c)^[l] z‖ →
                (∃ s : ℕ → ℝ,
                    (∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ Lands Btt.Rb c (s j) z) ∧
                      (∀ i j, i < j → j < q → s i < s j) ∧
                        ∀ j < q, ∃ m : ℤ, 2 ^ l * s j = s ((j + a) % q) + m) →
                  ∃ L : ℂ,
                    exp L = deriv (f c)^[l] z ∧
                      ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ 2 * (l * Real.log 2) / q * L.re

/-- continuity of the straightening at the points other than the root -/
def ChiCont : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ (c : ℕ → ℂ) (y : ℕ → M) (c₀ : ℂ) (y₀ : M),
        (∀ k, c k ∈ Co n t t' r ∧ c k ≠ r ∧ HRes (c k) n (y k)) →
          c₀ ∈ Co n t t' r →
            c₀ ≠ r → Tendsto c atTop (𝓝 c₀) → Tendsto y atTop (𝓝 y₀) → HRes c₀ n y₀

/-- the class `1/4` only at the root -/
def NotQuarter : Prop := ∀ n t t' r, Po n t t' r → ∀ c ∈ Co n t t' r, c ≠ r → ¬ HRes c n q4

/-- Realization of each nonroot straightening class away from the copy root. -/
def Onto : Prop := ∀ n t t' r, Po n t t' r → ∀ y : M, y ≠ q4 → ∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y

/-- Existence of a normalized quasiconformal conjugacy for equal straightening classes. -/
def PullBack : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ c₁ ∈ Co n t t' r,
        ∀ c₂ ∈ Co n t t' r,
          c₁ ≠ r →
            c₂ ≠ r →
              ∀ y,
                HRes c₁ n y →
                  HRes c₂ n y →
                    ∃ H : ℂ ≃ₜ ℂ,
                      (∃ K, IsQCGeometric H K) ∧
                        (∀ z, H (f c₁ z) = f c₂ (H z)) ∧
                          DifferentiableOn ℂ H (fill c₁)ᶜ ∧
                            Tendsto (fun z => H z / z) (cocompact ℂ) (𝓝 1) ∧
                              ∀ᵐ z ∂(volume.restrict (Kn c₁ n)), DifferentiableAt ℂ H z

/-- Local persistence of the straightening class under a normalized quasiconformal deformation. -/
def Deform : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ c₁ ∈ Co n t t' r,
        ∀ c₂,
          c₁ ≠ r →
            c₁ ≠ c₂ →
              ∀ y,
                HRes c₁ n y →
                  (∃ H : ℂ ≃ₜ ℂ,
                      (∃ K, IsQCGeometric H K) ∧
                        (∀ z, H (f c₁ z) = f c₂ (H z)) ∧
                          DifferentiableOn ℂ H (fill c₁)ᶜ ∧
                            Tendsto (fun z => H z / z) (cocompact ℂ) (𝓝 1) ∧
                              ∀ᵐ z ∂(volume.restrict (Kn c₁ n)), DifferentiableAt ℂ H z) →
                    ∀ᶠ c in 𝓝 c₁, c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y

/-- Uniqueness of the parameter in a copy with a given straightening class away from the root. -/
def Uniq : Prop :=
  ∀ n t t' r,
    Po n t t' r →
      ∀ c₁ ∈ Co n t t' r,
        ∀ c₂ ∈ Co n t t' r, c₁ ≠ r → c₂ ≠ r → ∀ y, HRes c₁ n y → HRes c₂ n y → c₁ = c₂

/-- Connectedness of the complement of each characteristic copy. -/
def CoFull : Prop := ∀ n t t' r, Po n t t' r → IsConnected (Co n t t' r)ᶜ

/-- Preservation of a connected complement under a continuous injection of a planar compactum. -/
def Borsuk : Prop :=
  ∀ (A : Set ℂ) (h : ℂ → ℂ),
    IsCompact A →
      IsPreconnected Aᶜ → ContinuousOn h A → InjOn h A → IsPreconnected (h '' A)ᶜ

/-- Density of the attracting locus along the boundary, expressed by closure inclusion. -/
def Dense : Prop := frontier M ⊆ closure Att

/-- periodic angles; `x`, `A`, `B` as in `AngleTuning.tune` -/
def TuneRay : Prop :=
  ∀ n (A B : ℕ) r,
    Po n (A / (2 ^ n - 1)) (B / (2 ^ n - 1)) r →
      ∀ x : List ℕ,
        x ≠ [] →
          (∀ b ∈ x, b = 0 ∨ b = 1) →
            ∀ y : M,
              PLands Btt.Phi (Sib.ang 1 x) y →
                y ≠ q4 →
                  ∃ c ∈ Co n (A / (2 ^ n - 1)) (B / (2 ^ n - 1)) r,
                    c ≠ r ∧
                      PLands Btt.Phi (Sib.ang n (x.map fun b => if b = 0 then A else B)) c ∧
                        HRes c n y

/-- Divisibility and nesting for intersecting characteristic copies. -/
def Nest : Prop :=
  ∀ n t t' r m s s' u,
    Po n t t' r →
      Po m s s' u →
        (Co n t t' r ∩ Co m s s' u).Nonempty →
          n ≤ m → n ∣ m ∧ Co m s s' u ⊆ Co n t t' r ∧ (n = m → t = s ∧ t' = s' ∧ r = u)

/-- Closure of tuning under composition, with its effect on the orbit portrait. -/
def Comp : Prop :=
  ∀ n t t' r τ m s s' u σ,
    Po n t t' r →
      Tuned n t t' r τ →
        Po m s s' u →
          Tuned m s s' u σ →
            ∃ a a' v,
              Po (n * m) a a' v ∧
                Tuned (n * m) a a' v (τ ∘ σ) ∧ (SameOrb a a' ↔ SameOrb s s')

/-- Existence of a characteristic copy of the exact period containing each nontrivial center. -/
def InCopy : Prop :=
  ∀ (c : ℂ) (p : ℕ),
    Function.minimalPeriod (f c) 0 = p →
      2 ≤ p → ∃ t t' r, Po p t t' r ∧ c ∈ Co p t t' r ∧ c ≠ r

/-- Coverage of the nonzero centers by the first-level tuning copies. -/
def LetterCover (T : TuningData) : Prop :=
  ∀ (c : ℂ) (p : ℕ), 0 < p → (f c)^[p] 0 = 0 → c ≠ 0 → ∃ i x, ((T.τ i x : M) : ℂ) = c

/--
what the top theorem needs of the constructed data, without the inputs that do not mention `T`
-/
structure Good (T : TuningData) (rot : T.P → ℝ) (𝒦 : List T.P → M → Set ℂ) : Prop where
  cover : LetterCover T
  copies : Fib.Copies T Btt.Phi Btt.Rb
  card : PrimCopy.CardSat T
  touch : Primitive.SatTouch T 𝒦
  small : PrimCopy.SmallP T 𝒦
  tuning : PrimCopy.TuningClassP T 𝒦
  nil : ∀ y : M, 𝒦 [] y = FJ y
  sat : ParamFacts.SatTuning T rot Btt.Rb
  ang : ParamFacts.AngleTuning T rot Btt.Phi Btt.Rb
  half : ∀ i, T.satellite i → |rot i| ≤ 1 / 2
  disks : Annul.DiskChoice T 𝒦

/-- The implication assembling the tuning system from its portrait and restriction results. -/
def Assembly : Prop :=
  DHT →
    Nest →
      InCopy → Comp → TuneRay → Persist → Semi → ResOff → ResRoot → ∃ T rot 𝒦, Good T rot 𝒦

/-! ## the closed-open argument, checked -/

theorem uniq_of (hP : PullBack) (hD : Deform)
    (hclosed :
      ∀ n t t' r,
        Po n t t' r →
          ∀ y : M,
            (∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y) →
              IsCompact {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y}) :
    Uniq := by
  intro n t t' r P c₁ h₁ c₂ h₂ hr₁ hr₂ y k₁ k₂
  by_contra hne
  set F := {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y} with hF
  have hc : IsCompact F := hclosed n t t' r P y ⟨c₁, h₁, hr₁, k₁⟩
  have ho : IsOpen F := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨a1, a2, a3⟩
    obtain ⟨d, hd, e1, e2, e3⟩ : ∃ d, c ≠ d ∧ d ∈ Co n t t' r ∧ d ≠ r ∧ HRes d n y :=
      by
      by_cases e : c = c₁
      · exact ⟨c₂, by rw [e]; exact hne, h₂, hr₂, k₂⟩
      · exact ⟨c₁, e, h₁, hr₁, k₁⟩
    exact hD n t t' r P c a1 d a2 hd y a3 (hP n t t' r P c a1 d e1 a2 e2 y a3 e3)
  rcases isClopen_iff.1 ⟨hc.isClosed, ho⟩ with h | h
  · exact (h ▸ (⟨h₁, hr₁, k₁⟩ : c₁ ∈ F) : c₁ ∈ (∅ : Set ℂ))
  · exact noncompact_univ ℂ (h ▸ hc)

theorem hres_unique {c : ℂ} {n : ℕ} (hn : 0 < n) {y y' : M} (h : HRes c n y)
    (h' : HRes c n y') : y = y' :=
  by
  obtain ⟨U, V, a, b⟩ := h
  obtain ⟨U', V', a', b'⟩ := h'
  have e := McL.mcM71 n c U V U' V' hn a a' b.1 b.2.1 b'.1
  exact Str.strUnique _ U V y y' a b ⟨b.1, b.2.1, by rw [e]; exact b'.2.2⟩

theorem closed_of (h1 : CoCompact) (h2 : ChiCont) (h3 : RootLimit) (h4 : NotQuarter) :
    ∀ n t t' r,
      Po n t t' r →
        ∀ y : M,
          (∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y) →
            IsCompact {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y} :=
  by
  rintro n t t' r P y ⟨a, ha, har, hay⟩
  refine (h1 n t t' r P).of_isClosed_subset (isSeqClosed_iff_isClosed.1 ?_) fun c hc => hc.1
  intro c c₀ hc hl
  have hm : c₀ ∈ Co n t t' r :=
    (h1 n t t' r P).isClosed.mem_of_tendsto hl (Eventually.of_forall fun k => (hc k).1)
  by_cases e : c₀ = r
  · have :=
      tendsto_nhds_unique (h3 n t t' r P c (fun _ => y) hc (e ▸ hl)) tendsto_const_nhds
    exact absurd (this ▸ hay) (h4 n t t' r P a ha har)
  · exact ⟨hm, e, h2 n t t' r P c (fun _ => y) c₀ y hc hm e hl tendsto_const_nhds⟩

/-- **The packages give the tuning theorem.** -/
theorem dht_of (hO : ResOff) (hR : ResRoot) (h1 : CoCompact) (h2 : ChiCont) (h3 : RootLimit)
    (h4 : NotQuarter) (hU : Uniq) (hS : Onto) : DHT := by
  classical
  intro n t t' r P
  have hn : 0 < n := by have := P.two_le; omega
  have hr : r ∈ Co n t t' r := ⟨P.root_mem, Or.inl rfl⟩
  choose g g1 g2 g3 using hS n t t' r P
  let τ : M → M := fun y => if h : y = q4 then ⟨r, P.root_mem⟩ else ⟨g y h, (g1 y h).1⟩
  have t0 : ((τ q4 : M) : ℂ) = r := by simp [τ]
  have t1 : ∀ y (h : y ≠ q4), ((τ y : M) : ℂ) = g y h := fun y h => by simp [τ, h]
  have tm : ∀ y, ((τ y : M) : ℂ) ∈ Co n t t' r := fun y =>
    by
    by_cases h : y = q4
    · rw [h, t0]; exact hr
    · rw [t1 y h]; exact g1 y h
  have key : ∀ y : M, ∀ c ∈ Co n t t' r, c ≠ r → HRes c n y → ((τ y : M) : ℂ) = c :=
    fun y c hc hcr hy =>
    by
    have h : y ≠ q4 := fun h => h4 n t t' r P c hc hcr (h ▸ hy)
    rw [t1 y h]; exact hU n t t' r P _ (g1 y h) c hc (g2 y h) hcr y (g3 y h) hy
  refine ⟨τ, ?_, ?_, ?_, t0, ?_⟩
  · refine
      continuous_iff_continuousAt.2 fun y => tendsto_nhds_iff_seq_tendsto.2 fun u hu => ?_
    refine tendsto_subtype_rng.2 (tendsto_of_subseq_tendsto fun ns hns => ?_)
    obtain ⟨c, hc, φ, hφ, hl⟩ := (h1 n t t' r P).tendsto_subseq fun k => tm (u (ns k))
    refine ⟨φ, ?_⟩
    have hy : Tendsto (fun k => u (ns (φ k))) atTop (𝓝 y) :=
      hu.comp (hns.comp hφ.tendsto_atTop)
    have hc' : ((τ y : M) : ℂ) = c :=
      by
      by_cases hq : ∃ᶠ k in atTop, u (ns (φ k)) = q4
      · obtain ⟨ρ, hρ, hρ'⟩ := extraction_of_frequently_atTop hq
        have e1 : y = q4 :=
          tendsto_nhds_unique (hy.comp hρ.tendsto_atTop)
            (by simp only [Function.comp_def, hρ']; exact tendsto_const_nhds)
        have e2 : c = r :=
          tendsto_nhds_unique (hl.comp hρ.tendsto_atTop)
            (by simp only [Function.comp_def, hρ', t0]; exact tendsto_const_nhds)
        rw [e1, t0, e2]
      · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hq)
        have hs := tendsto_add_atTop_nat N
        have hA :
          ∀ k,
            ((τ (u (ns (φ (k + N)))) : M) : ℂ) ∈ Co n t t' r ∧
              ((τ (u (ns (φ (k + N)))) : M) : ℂ) ≠ r ∧
                HRes (τ (u (ns (φ (k + N)))) : M) n (u (ns (φ (k + N)))) :=
          fun k => by
          have h := hN (k + N) (by omega)
          rw [t1 _ h]; exact ⟨g1 _ h, g2 _ h, g3 _ h⟩
        by_cases e : c = r
        · have := tendsto_nhds_unique (h3 n t t' r P _ _ hA (e ▸ hl.comp hs)) (hy.comp hs)
          rw [← this, t0, e]
        · exact key y c hc e (h2 n t t' r P _ _ c y hA hc e (hl.comp hs) (hy.comp hs))
    rw [hc']; exact hl
  · intro y y' h
    have h' : ((τ y : M) : ℂ) = τ y' := congrArg Subtype.val h
    by_cases a : y = q4 <;> by_cases b : y' = q4
    · rw [a, b]
    · rw [a, t0, t1 y' b] at h'; exact absurd h'.symm (g2 y' b)
    · rw [b, t0, t1 y a] at h'; exact absurd h' (g2 y a)
    · rw [t1 y a, t1 y' b] at h'
      exact hres_unique hn (g3 y a) (h' ▸ g3 y' b)
  · refine Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact tm y
    · by_cases e : c = r
      · exact ⟨τ q4, ⟨q4, rfl⟩, t0.trans e.symm⟩
      · obtain ⟨U, V, β, a1, a2, a3, -⟩ := hO n t t' r P c hc e
        obtain ⟨y, hy⟩ := Str.strExists _ U V a1 a2 a3
        exact ⟨τ y, ⟨y, rfl⟩, key y c hc e ⟨U, V, a1, a2, a3, hy⟩⟩
  · intro y hy
    by_cases h : y = q4
    · obtain ⟨U, V, a1, a2, -⟩ := hR n t t' r P (hy.resolve_left (not_not.2 h))
      rw [h, t0]; exact ⟨U, V, a1, a2⟩
    · rw [t1 y h]; exact g3 y h

/-- `AllCenters` from `LetterCover`: only the period of the center in the copy is needed -/
theorem allCenters_of {T : TuningData} (hL : LetterCover T)
    (hdesc :
      ∀ (i : T.P) (x : M) (p : ℕ),
        0 < p → (f (T.τ i x : M))^[p] 0 = 0 → ∃ q, 0 < q ∧ q < p ∧ (f (x : ℂ))^[q] 0 = 0) :
    AllCenters T := by
  intro c p
  induction p using Nat.strong_induction_on generalizing c with
  | _ p ih =>
    intro hp h
    by_cases h0 : c = 0
    · exact ⟨[], h0.symm⟩
    · obtain ⟨i, x, rfl⟩ := hL c p hp h h0
      obtain ⟨q, hq, hqp, hx⟩ := hdesc i x p hp h
      obtain ⟨u, hu⟩ := ih q hqp x hq hx
      refine ⟨i :: u, ?_⟩
      have : T.comp u ⟨0, zero_mem_M⟩ = x := Subtype.ext hu
      change ((T.comp (i :: u) ⟨0, zero_mem_M⟩ : M) : ℂ) = _
      simp [TuningData.comp, this]

end MLC.Tun
