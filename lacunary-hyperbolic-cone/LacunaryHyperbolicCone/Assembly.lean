/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import LacunaryHyperbolicCone.Relators

@[expose] public section

/-!
# Steps of the proof and their assembly

Each step is a proposition `def … : Prop`, proved in its own file. The theorem
`Assembly.main_of_steps` deduces the main statement from the steps, and `Main.lean` puts the proofs
together.
-/

noncomputable section
namespace LacunaryHyperbolic

open Filter Topology
namespace ConeModels

def BoundedSeq (G : Type) [Group G] [MetricSpace G]
    (d : ℕ → ℝ) (ω : Ultrafilter ℕ) :=
  {a : ℕ → G // ∃ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (a n) 1 / d n ≤ C}

structure ConeModel (G : Type) [Group G] [MetricSpace G]
    (d : ℕ → ℝ) (ω : Ultrafilter ℕ) where
  Carrier : Type
  metric : MetricSpace Carrier
  project : BoundedSeq G d ω → Carrier
  surjective : Function.Surjective project
  distance_limit : ∀ a b, Tendsto (fun n ↦ dist (a.val n) (b.val n) / d n)
    (ω : Filter ℕ) (𝓝 (@dist Carrier metric.toDist (project a) (project b)))

attribute [instance] ConeModel.metric

def IsRealTree (T : Type) [MetricSpace T] : Prop :=
  (∀ x y : T, ∃ γ : ℝ → T, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|) ∧
  (∀ x y z w : T, dist x y + dist z w ≤
    max (dist x z + dist y w) (dist x w + dist y z))

def TreeCircleConclusion {G : Type} [Group G] [MetricSpace G]
    {d : ℕ → ℝ} {ω : Ultrafilter ℕ} (C : ConeModel G d ω) : Prop :=
  (∃ (T : Type) (m : MetricSpace T), @IsRealTree T m ∧ Nontrivial T ∧
    ∃ f : C.Carrier ≃ T × AddCircle (1 : ℝ), ∃ L : ℝ, 0 < L ∧
      ∀ x y : C.Carrier,
        dist (f x).1 (f y).1 + dist (f x).2 (f y).2 ≤ L * dist x y ∧
        dist x y ≤ L * (dist (f x).1 (f y).1 + dist (f x).2 (f y).2)) ∧
  (∀ x : C.Carrier, Nonempty (FundamentalGroup C.Carrier x ≃* Multiplicative ℤ))

/-- The main statement in terms of `ConeModel`, with a nondecreasing scale. -/
def MainStatement : Prop :=
    ∃ (G : Type) (g : Group G) (P : @Group.Generators G g (Fin 2)),
      letI : Group G := g
      letI : NormedGroup G := P.normedGroup
      ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Monotone d ∧ Tendsto d atTop atTop ∧
        ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite →
          ∃ C : ConeModel G d ω, TreeCircleConclusion C

end ConeModels

namespace Assembly
open ConeModels Relators

/-! ## Common vocabulary -/

/-- Points of a cone. This is `M.Carrier`, but the metric of `G` is found by unification, because
word metrics are not global instances. -/
abbrev Pts {G : Type} {_ : Group G} {_ : MetricSpace G} {d : ℕ → ℝ} {ω : Ultrafilter ℕ}
    (M : ConeModel G d ω) : Type := M.Carrier

/-- The metric of `ConeModel.metric`, also found by unification. -/
instance coneMetric {G : Type} {_ : Group G} {_ : MetricSpace G} {d : ℕ → ℝ} {ω : Ultrafilter ℕ}
    (M : ConeModel G d ω) : MetricSpace (Pts M) := M.metric

/-- Word metric, the same instance that is used in the final statement. -/
abbrev wm {G : Type} [Group G] (P : Group.Generators G (Fin 2)) : MetricSpace G :=
  P.normedGroup.toMetricSpace

/-- A cone of `G` with the word metric of `P`. -/
abbrev WCone {G : Type} [Group G] (P : Group.Generators G (Fin 2)) (d : ℕ → ℝ)
    (ω : Ultrafilter ℕ) := @ConeModel G _ (wm P) d ω

/-- Induced metric on a subgroup. -/
abbrev wmSub {G : Type} [Group G] (P : Group.Generators G (Fin 2)) (N : Subgroup G) :
    MetricSpace N := letI := wm P; inferInstance

/-- A cone of a subgroup with the metric **induced** from `G`. -/
abbrev SCone {G : Type} [Group G] (P : Group.Generators G (Fin 2)) (N : Subgroup G)
    (d : ℕ → ℝ) (ω : Ultrafilter ℕ) :=
  @ConeModel N _ (wmSub P N) d ω

/-- The four-point inequality with zero error. -/
def FourPoint (T : Type) [MetricSpace T] : Prop :=
  ∀ x y z w : T, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-- Four points with additive error `e` in the ball of radius `ρ`, for word lengths. -/
def LocalFourPoint {G : Type} [Group G] (P : Group.Generators G (Fin 2)) (ρ e : ℝ) : Prop :=
  ∀ x y z w : G, (P.wordLength x : ℝ) ≤ ρ → (P.wordLength y : ℝ) ≤ ρ →
    (P.wordLength z : ℝ) ≤ ρ → (P.wordLength w : ℝ) ≤ ρ →
    (P.wordLength (x⁻¹ * y) : ℝ) + P.wordLength (z⁻¹ * w) ≤
      max ((P.wordLength (x⁻¹ * z) : ℝ) + P.wordLength (y⁻¹ * w))
        ((P.wordLength (x⁻¹ * w) : ℝ) + P.wordLength (y⁻¹ * z)) + e

/-- Canonical generators of a group presented with two letters. -/
def pgen (S : Set (FreeGroup (Fin 2))) : Group.Generators (PresentedGroup S) (Fin 2) :=
  ⟨PresentedGroup.of, PresentedGroup.closure_range_of S⟩

/-- Relators of `H = ⟨a,b | Rₙ⟩`. -/
def hrels (R : ℕ → Word) : Set (FreeGroup (Fin 2)) := Set.range fun n ↦ FreeGroup.mk (R n)

/-- The central extension, with the relators `rels` used by `Relators.eval`. -/
abbrev GG (R : ℕ → Word) (k : ℕ → ℕ) := PresentedGroup (rels R k)
abbrev HR (R : ℕ → Word) := PresentedGroup (hrels R)

theorem hrel_one (R : ℕ → Word) (n : ℕ) :
    PresentedGroup.mk (hrels R) (FreeGroup.mk (R n)) = 1 :=
  PresentedGroup.one_of_mem ⟨n, rfl⟩

/-- The projection `G → H`. -/
def proj (R : ℕ → Word) (k : ℕ → ℕ) : GG R k →* HR R :=
  PresentedGroup.toGroup (f := PresentedGroup.of) (by
    have h : FreeGroup.lift (PresentedGroup.of (rels := hrels R)) = PresentedGroup.mk (hrels R) := by
      ext i; simp [PresentedGroup.of]
    rw [h]
    rintro r (⟨n, rfl⟩ | ⟨n, s, rfl⟩)
    · rw [map_pow, hrel_one, one_pow]
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hrel_one]; group)

/-- Length of the relator, as a real number. -/
def rl (R : ℕ → Word) (n : ℕ) : ℝ := (R n).length

/-- The scale `dₙ = kₙ rₙ`. -/
def esc (R : ℕ → Word) (k : ℕ → ℕ) (n : ℕ) : ℝ := k n * rl R n

/-- Growth conditions. The last one implies `dₙ = o(rₙ₊₁)`. -/
structure Scales (R : ℕ → Word) (k : ℕ → ℕ) : Prop where
  two_le : ∀ n, 2 ≤ k n
  k_top : Tendsto k atTop atTop
  k_mono : Monotone k
  mono : StrictMono fun n ↦ (R n).length
  long : ∀ n, 1000 ≤ (R n).length
  small : Tendsto (fun n ↦ (∑ i ∈ Finset.range n, esc R k i) / rl R n) atTop (𝓝 0)

/-! ## Steps -/

/-- Lemma 5.10 for a classical C'(1/24) family. -/
def LengthComparison : Prop :=
  ∀ (R : ℕ → Word) (k : ℕ → ℕ), ClassicalData R → (∀ n, 2 ≤ k n) → ∀ (n : ℕ) (U : Word),
    (∃ a b : Word, (List.replicate (k n) (R n)).flatten = a ++ U ++ b) →
    2 * U.length ≤ k n * (R n).length →
    ∀ V : Word, eval R k U = eval R k V → U.length ≤ 8 * V.length

/-- Local hyperbolicity of `H`: error `K rₙ` in the ball of radius `c rₙ₊₁`, with universal
constants. The relators are assumed to be long (`1000 ≤ rₙ`), to absorb additive constants. -/
def LocalHyperbolicity : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ R : ℕ → Word, ClassicalData R →
    StrictMono (fun n ↦ (R n).length) → (∀ n, 1000 ≤ (R n).length) →
    ∀ n, LocalFourPoint (pgen (hrels R)) (c * rl R (n + 1)) (K * rl R n)

/-- Passage to the cone: an error `o(dₙ)` in balls of radius `O(dₙ)` gives the exact four-point
condition. -/
def FourPointLimit : Prop :=
  ∀ (G : Type) [Group G] (P : Group.Generators G (Fin 2)) (d : ℕ → ℝ) (ω : Ultrafilter ℕ),
    (∀ n, 0 < d n) → ∀ e : ℕ → ℝ, Tendsto (fun n ↦ e n / d n) (ω : Filter ℕ) (𝓝 0) →
    (∀ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), LocalFourPoint P (C * d n) (e n)) →
    ∀ M : WCone P d ω, FourPoint (Pts M)

/-- Existence of the cone for any metric. It is used for `G`, for `H` and for the kernel. -/
def ConeExists : Prop :=
  ∀ (G : Type) [Group G] [MetricSpace G] (d : ℕ → ℝ) (ω : Ultrafilter ℕ),
    (∀ n, 0 < d n) → Nonempty (ConeModel G d ω)

/-- The four-point condition in the cone of a finitely generated group gives a real tree. -/
def ConeIsTree : Prop :=
  ∀ (G : Type) [Group G] (P : Group.Generators G (Fin 2)) (d : ℕ → ℝ) (ω : Ultrafilter ℕ),
    (∀ n, 0 < d n) → Tendsto d atTop atTop → (ω : Filter ℕ) ≤ cofinite →
    ∀ M : WCone P d ω, FourPoint (Pts M) → IsRealTree (Pts M)

/-- Theorem 5.6 of the paper. The quotient is given by a homomorphism with central kernel that
respects the generators, so that the metric of the quotient is the word metric of `H`. -/
def ConeProduct : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (P : Group.Generators G (Fin 2))
    (Q : Group.Generators H (Fin 2)) (π : G →* H), (∀ i, π (P.val i) = Q.val i) →
    π.ker ≤ Subgroup.center G →
    ∀ (d : ℕ → ℝ) (ω : Ultrafilter ℕ),
    (∀ n, 0 < d n) → Tendsto d atTop atTop → (ω : Filter ℕ) ≤ cofinite →
    ∀ (MG : WCone P d ω) (MH : WCone Q d ω) (MN : SCone P π.ker d ω),
    IsRealTree (Pts MH) →
    ∃ f : (Pts MG) ≃ (Pts MH) × (Pts MN), ∃ L : ℝ, 0 < L ∧ ∀ x y : (Pts MG),
      dist (f x).1 (f y).1 + dist (f x).2 (f y).2 ≤ L * dist x y ∧
      dist x y ≤ L * (dist (f x).1 (f y).1 + dist (f x).2 (f y).2)

/-- Existence of a suitable family of relators. -/
def FamilyExists : Prop :=
  ∃ (R : ℕ → Word) (k : ℕ → ℕ), ClassicalData R ∧ Scales R k

/-- The cone of `H` has more than one point. -/
def ConeNontrivial : Prop :=
  ∀ (R : ℕ → Word) (k : ℕ → ℕ), ClassicalData R → Scales R k →
    ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite →
    ∀ M : WCone (pgen (hrels R)) (esc R k) ω, Nontrivial (Pts M)

/-- The cone of the central kernel is bi-Lipschitz equivalent to a circle. -/
def KernelCircle : Prop :=
  ∀ (R : ℕ → Word) (k : ℕ → ℕ), ClassicalData R → Scales R k →
    ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite →
    ∀ M : SCone (pgen (rels R k)) (proj R k).ker (esc R k) ω,
    ∃ f : (Pts M) ≃ AddCircle (1 : ℝ), ∃ L : ℝ, 0 < L ∧ ∀ x y : (Pts M),
      dist (f x) (f y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f x) (f y)

/-- Fundamental group of a space that is bi-Lipschitz equivalent to a tree times a circle. -/
def TreeCirclePi1 : Prop :=
  ∀ (X T : Type) [MetricSpace X] [MetricSpace T], IsRealTree T →
    ∀ (f : X ≃ T × AddCircle (1 : ℝ)) (L : ℝ), 0 < L →
    (∀ x y : X, dist (f x).1 (f y).1 + dist (f x).2 (f y).2 ≤ L * dist x y ∧
        dist x y ≤ L * (dist (f x).1 (f y).1 + dist (f x).2 (f y).2)) →
    ∀ x : X, Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ)

/-! ## Deduction -/

theorem proj_gen (R : ℕ → Word) (k : ℕ → ℕ) (i : Fin 2) :
    proj R k ((pgen (rels R k)).val i) = (pgen (hrels R)).val i :=
  PresentedGroup.toGroup.of _

theorem proj_mk (R : ℕ → Word) (k : ℕ → ℕ) (w : FreeGroup (Fin 2)) :
    proj R k (PresentedGroup.mk _ w) = PresentedGroup.mk _ w := by
  have h : (proj R k).comp (PresentedGroup.mk (rels R k)) = PresentedGroup.mk (hrels R) := by
    ext i; exact proj_gen R k i
  exact congrArg (fun f : FreeGroup (Fin 2) →* HR R ↦ f w) h

/-- The relators are central in `G`. -/
theorem rel_central (R : ℕ → Word) (k : ℕ → ℕ) (n : ℕ) :
    PresentedGroup.mk (rels R k) (FreeGroup.mk (R n)) ∈ Subgroup.center (GG R k) := by
  set z := PresentedGroup.mk (rels R k) (FreeGroup.mk (R n)) with hz
  have hs : ∀ s, PresentedGroup.of s ∈ Subgroup.centralizer ({z} : Set (GG R k)) := by
    intro s
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h : PresentedGroup.mk (rels R k) (FreeGroup.mk (R n) * FreeGroup.of s *
      (FreeGroup.mk (R n))⁻¹ * (FreeGroup.of s)⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Or.inr ⟨n, s, rfl⟩)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hz, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  rw [Subgroup.mem_center_iff]
  intro g
  have hg := PresentedGroup.generated_by (rels R k) _ hs g
  exact Subgroup.mem_centralizer_singleton_iff.mp hg

/-- The kernel of `G → H` is the subgroup generated by the relators. -/
theorem ker_eq (R : ℕ → Word) (k : ℕ → ℕ) : (proj R k).ker =
    Subgroup.closure (Set.range fun n ↦ PresentedGroup.mk (rels R k) (FreeGroup.mk (R n))) := by
  set N := Subgroup.closure (Set.range fun n ↦ PresentedGroup.mk (rels R k) (FreeGroup.mk (R n)))
  have hc : N ≤ Subgroup.center (GG R k) := by
    rw [Subgroup.closure_le]; rintro _ ⟨n, rfl⟩; exact rel_central R k n
  have : N.Normal := ⟨fun x hx g ↦ by
    rw [Subgroup.mem_center_iff.mp (hc hx) g, mul_inv_cancel_right]; exact hx⟩
  apply le_antisymm
  · intro g hg
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
    rw [MonoidHom.mem_ker, proj_mk, PresentedGroup.mk_eq_one_iff] at hg
    have : Subgroup.normalClosure (hrels R) ≤ N.comap (PresentedGroup.mk (rels R k)) := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨n, rfl⟩
      exact Subgroup.subset_closure ⟨n, rfl⟩
    exact this hg
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, proj_mk, hrel_one]

theorem ker_central (R : ℕ → Word) (k : ℕ → ℕ) :
    (proj R k).ker ≤ Subgroup.center (GG R k) := by
  rw [ker_eq, Subgroup.closure_le]; rintro _ ⟨n, rfl⟩; exact rel_central R k n

section Growth
variable {R : ℕ → Word} {k : ℕ → ℕ} (hR : ClassicalData R) (h : Scales R k)
include hR

theorem rl_pos (n : ℕ) : 0 < rl R n := Nat.cast_pos.mpr (hR.1 n).1

include h

theorem esc_pos (n : ℕ) : 0 < esc R k n :=
  mul_pos (by exact_mod_cast (by have := h.two_le n; omega : 0 < k n)) (rl_pos hR n)

theorem esc_top : Tendsto (esc R k) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.comp h.k_top)
  have h1 : (1 : ℝ) ≤ rl R n := Nat.one_le_cast.mpr (hR.1 n).1
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

/-- `dₙ = o(rₙ₊₁)`. -/
theorem esc_small : Tendsto (fun n ↦ esc R k n / rl R (n + 1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (div_pos (esc_pos hR h n) (rl_pos hR _)).le) (fun n ↦ ?_)
    (h.small.comp (tendsto_add_atTop_nat 1))
  refine div_le_div_of_nonneg_right ?_ (rl_pos hR _).le
  exact Finset.single_le_sum (f := esc R k) (fun i _ ↦ (esc_pos hR h i).le)
    (Finset.self_mem_range_succ n)

end Growth

/-- The main statement follows from the steps. -/
theorem main_of_steps (hB : LocalHyperbolicity) (hBL : FourPointLimit) (hC : ConeExists)
    (hT : ConeIsTree) (hP : ConeProduct) (hF : FamilyExists)
    (hNT : ConeNontrivial) (hS : KernelCircle) (hπ : TreeCirclePi1) :
    ConeModels.MainStatement := by
  obtain ⟨R, k, hR, hE⟩ := hF
  obtain ⟨K, c, hK, hc, hB⟩ := hB
  have hd := esc_pos hR hE
  have hdt := esc_top hR hE
  have hdm : Monotone (esc R k) := fun m n h ↦
    mul_le_mul (Nat.cast_le.2 (hE.k_mono h)) (Nat.cast_le.2 (hE.mono.monotone h))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨GG R k, inferInstance, pgen (rels R k), esc R k, hd, hdm, hdt, fun ω hω ↦ ?_⟩
  have hω' : (ω : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hω
  obtain ⟨MG⟩ := @hC (GG R k) _ (wm (pgen (rels R k))) (esc R k) ω hd
  obtain ⟨MH⟩ := @hC (HR R) _ (wm (pgen (hrels R))) (esc R k) ω hd
  obtain ⟨MN⟩ : Nonempty (SCone (pgen (rels R k)) (proj R k).ker (esc R k) ω) :=
    @hC (proj R k).ker _ (wmSub _ _) (esc R k) ω hd
  have h4 : FourPoint (Pts MH) := by
    refine hBL (HR R) (pgen (hrels R)) (esc R k) ω hd (fun n ↦ K * rl R n) ?_ (fun C ↦ ?_) MH
    · have h1 : Tendsto (fun n ↦ K * ((k n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hE.k_top).inv_tendsto_atTop.const_mul K
      refine (h1.congr fun n ↦ ?_).mono_left hω'
      have := (rl_pos hR n).ne'
      have hk : (k n : ℝ) ≠ 0 := by have := hE.two_le n; positivity
      unfold esc; field_simp
    · have h2 : Tendsto (fun n ↦ C * (esc R k n / rl R (n + 1))) atTop (𝓝 0) := by
        simpa using (esc_small hR hE).const_mul C
      refine Filter.Eventually.filter_mono hω' ?_
      filter_upwards [h2.eventually_lt_const hc] with n hn
      have hr := rl_pos hR (n + 1)
      have hle : C * esc R k n ≤ c * rl R (n + 1) := by
        rw [← mul_div_assoc, div_lt_iff₀ hr] at hn; exact hn.le
      intro x y z w hx hy hz hw
      exact hB R hR hE.mono hE.long n x y z w (hx.trans hle) (hy.trans hle) (hz.trans hle) (hw.trans hle)
  have htree := hT _ _ _ ω hd hdt hω MH h4
  obtain ⟨f, L, hL, hf⟩ := hP _ _ _ _ (proj R k) (proj_gen R k) (ker_central R k) _ ω hd hdt hω
    MG MH MN htree
  obtain ⟨g, L', hL', hg⟩ := hS R k hR hE ω hω MN
  have key : ∀ x y : (Pts MG),
      dist ((f.trans (.prodCongr (.refl _) g)) x).1 ((f.trans (.prodCongr (.refl _) g)) y).1 +
        dist ((f.trans (.prodCongr (.refl _) g)) x).2 ((f.trans (.prodCongr (.refl _) g)) y).2 ≤
          (L * (1 + L')) * dist x y ∧
      dist x y ≤ (L * (1 + L')) *
        (dist ((f.trans (.prodCongr (.refl _) g)) x).1 ((f.trans (.prodCongr (.refl _) g)) y).1 +
        dist ((f.trans (.prodCongr (.refl _) g)) x).2 ((f.trans (.prodCongr (.refl _) g)) y).2) := by
    intro x y
    obtain ⟨h1, h2⟩ := hf x y
    obtain ⟨h3, h4⟩ := hg (f x).2 (f y).2
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    set a := dist (f x).1 (f y).1
    set b := dist (f x).2 (f y).2
    set b' := dist (g (f x).2) (g (f y).2)
    have ha : 0 ≤ a := dist_nonneg
    have hb : 0 ≤ b := dist_nonneg
    have hb' : 0 ≤ b' := dist_nonneg
    constructor
    · calc a + b' ≤ (1 + L') * (a + b) := by nlinarith
        _ ≤ (1 + L') * (L * dist x y) := by gcongr
        _ = _ := by ring
    · calc dist x y ≤ L * (a + b) := h2
        _ ≤ L * ((1 + L') * (a + b')) := by gcongr; nlinarith
        _ = _ := by ring
  have hLL : 0 < L * (1 + L') := by positivity
  exact ⟨MG, ⟨(Pts MH), inferInstance, htree, hNT R k hR hE ω hω MH, _, _, hLL, key⟩,
    hπ _ _ htree _ _ hLL key⟩

end Assembly

end LacunaryHyperbolic
