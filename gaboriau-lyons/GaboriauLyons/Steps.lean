/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Statement
public import GaboriauLyons.NonBridges
public import GaboriauLyons.Matching

@[expose] public section

/-!
# The steps of the proof

Definitions and intermediate statements shared by the other files.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval symmDiff

namespace GaboriauLyons

/-- An edge `(c, x)` joins `x` to `γ c • x`. `Link T E γ c x` is the connection by orbits of `T` and
by the edges `(i, y)`, with `y ∈ E i`, other than `(c, x)`. -/
def Link {Γ X C : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (T : X ≃ᵐ X) (E : C → Set X)
    (γ : C → Γ) (c : C) (x : X) : X → X → Prop :=
  Relation.EqvGen fun y z => z = T y ∨ ∃ i, y ∈ E i ∧ z = γ i • y ∧ (i, y) ≠ (c, x)

/-- Every edge of `E` is a bridge of the graph formed by the orbits of `T` and the edges of `E`. -/
def Bridges {Γ X C : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) (E : C → Set X) (γ : C → Γ) : Prop :=
  ∀ᵐ x ∂μ, ∀ c, x ∈ E c → ¬ Link T E γ c x x (γ c • x)

/-- An ergodic transformation `T` inside the orbits of `Γ` and bridges of total measure at least `1`
give an essentially free ergodic action of `F₂` inside the orbits of `Γ`, with `T` as the first
generator. -/
def FreeActionStatement : Prop :=
  ∀ (Γ X : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    (∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) →
    ∀ (T : X ≃ᵐ X), Ergodic T μ → (∀ᵐ x ∂μ, ∃ g : Γ, T x = g • x) →
    ∀ (C : Type) [Countable C] (E : C → Set X) (γ : C → Γ), (∀ c, MeasurableSet (E c)) →
      1 ≤ ∑' c, μ (E c) → Bridges μ T E γ →
      ∃ a : FreeGroup (Fin 2) →* Equiv.Perm X, IsFreeErgodicAction μ a ∧
        (a (.of 0) = T.toEquiv) ∧ ∀ᵐ x ∂μ, ∀ g, ∃ h : Γ, a g x = h • x

/-- The only consequence of nonamenability that the proof uses: a symmetric kernel `G` of infinite
mass and a positive finite weight `w` with `∑ G(s) w(su) ≤ C w(u)`. -/
def GreenWeightStatement : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ], ¬ Amenable Γ →
    ∃ (G w : Γ → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ∞ ∧ (∀ s, G s ≠ ∞) ∧ (∀ s, G s⁻¹ = G s) ∧
      ∑' s, G s = ∞ ∧ (∀ u, w u ≠ 0 ∧ w u ≠ ∞) ∧ ∀ u, ∑' s, G s * w (s * u) ≤ C * w u

/-- A stage matches `ℬ`-measurable sets of equal measure along open edges, with `ℬ'`-measurable
pieces. -/
def Stage {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (μ : Measure X)
    (ℬ ℬ' : MeasurableSpace X) (O : ℕ → Set X) (γ : ℕ → Γ) : Prop :=
  ∀ A B : Set X, MeasurableSet[ℬ] A → MeasurableSet[ℬ] B → μ A = μ B →
    ∃ S : ℕ → Set X, (∀ i, MeasurableSet[ℬ'] (S i)) ∧ (∀ i, S i ⊆ A ∩ O i) ∧
      (∀ i, ((γ i)⁻¹ • ·) ⁻¹' S i ⊆ B) ∧ Pairwise (Function.onFun Disjoint S) ∧
      Pairwise (Function.onFun Disjoint fun i => ((γ i)⁻¹ • ·) ⁻¹' S i) ∧
      μ (A \ ⋃ i, S i) = 0 ∧ μ (B \ ⋃ i, ((γ i)⁻¹ • ·) ⁻¹' S i) = 0

/-- `exists_matching` gives a stage between `𝒜 0` and any `ℬ'` that contains every `𝒜 i`. -/
theorem stage_of_mixing {Γ X : Type*} [Group Γ] [MulAction Γ X] (ℬ' : MeasurableSpace X)
    [m0 : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    (𝒜 : ℕ → MeasurableSpace X) (h𝒜 : Monotone 𝒜) (hle : ∀ i, 𝒜 i ≤ m0)
    (hinv : ∀ i (g : Γ) s, MeasurableSet[𝒜 i] s → MeasurableSet[𝒜 i] ((g • ·) ⁻¹' s))
    (γ : ℕ → Γ) (p : ℕ → ℝ≥0∞) (O : ℕ → Set X) (hO : ∀ i, MeasurableSet[𝒜 (i + 1)] (O i))
    (hind : ∀ i s, MeasurableSet[𝒜 i] s → μ (s ∩ O i) = μ s * p i)
    (hmix : ∀ S T, MeasurableSet S → MeasurableSet T → μ S ≠ 0 → μ T ≠ 0 →
      ∑' i, μ (S ∩ (γ i • ·) ⁻¹' T) * p i = ∞)
    (hℬ : ∀ i, 𝒜 i ≤ ℬ') : @Stage Γ X _ _ m0 μ (𝒜 0) ℬ' O γ := by
  intro A B hA hB hAB
  obtain ⟨S, h1, h2⟩ := exists_matching hmp 𝒜 h𝒜 hle hinv γ p O hO hind hmix hA hB hAB
  exact ⟨S, fun i => hℬ _ _ (h1 i), h2⟩

/-- The tower. `ℬ n` contains the labels of level `0` and of the stages before `n`. Density is
required with respect to all measurable subsets of `X`. -/
def TowerStatement : Prop :=
  ∀ (Γ X : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [m0 : MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
    (∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) →
    ∀ ℬ : ℕ → MeasurableSpace X, Monotone ℬ → (∀ n, ℬ n ≤ m0) →
      (∀ n (g : Γ) s, MeasurableSet[ℬ n] s → MeasurableSet[ℬ n] ((g • ·) ⁻¹' s)) →
      (∃ f : X → ℝ, Measurable[ℬ 0] f ∧ ∀ c, μ (f ⁻¹' {c}) = 0) →
      (∀ s, MeasurableSet s → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ n D, MeasurableSet[ℬ n] D ∧ μ (s ∆ D) < ε) →
      ∀ (O : ℕ → ℕ → Set X) (γ : ℕ → ℕ → Γ), (∀ n, Stage μ (ℬ n) (ℬ (n + 1)) (O n) (γ n)) →
        ∃ T : X ≃ᵐ X, Ergodic T μ ∧
          ∀ x, Relation.EqvGen (fun y z => ∃ n j, y ∈ O n j ∧ z = γ n j • y) x (T x)

/-- Labels: `I` has a countable family of independent uniform variables that generates its
σ-algebra up to null sets. -/
def LabelStatement : Prop :=
  ∀ (ι : Type) [Countable ι], Nonempty ι → ∃ ℓ : ι → I → I, (∀ i, Measurable (ℓ i)) ∧
    ProbabilityTheory.iIndepFun ℓ (volume : Measure I) ∧
    (∀ i, (volume : Measure I).map (ℓ i) = volume) ∧
    ∀ s : Set I, MeasurableSet s →
      ∃ t, MeasurableSet[⨆ i, MeasurableSpace.comap (ℓ i) inferInstance] t ∧ volume (s ∆ t) = 0

end GaboriauLyons
