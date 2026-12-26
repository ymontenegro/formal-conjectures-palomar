/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# Mader's theorem on disjoint `S`-paths

Let `G` be a finite simple graph and let some of its vertices, the terminals, be divided into
disjoint classes. An `S`-path is a path whose ends are in different classes. Mader (1978) proved
that the maximum number of pairwise vertex-disjoint `S`-paths is the minimum of
`|U₀| + ∑ᵢ ⌊|Bᵢ| / 2⌋` over the partitions `U₀, U₁, …, Uₙ` of the vertices such that every `S`-path
that avoids `U₀` traverses an edge with both ends in the same `Uᵢ`. Here `Bᵢ` is the set of vertices
of `Uᵢ` that are terminals or have a neighbour outside `U₀ ∪ Uᵢ`.

As in Schrijver (2001), an `S`-path may have terminals in its interior. The theorem
`mader_S_paths_strict` is the version for paths with no terminal in their interior. The theorem
`gallai_T_paths` of Gallai (1961) is the case in which every class has one vertex, with its own
formula for the minimum.
-/

@[expose] public section

namespace SimpleGraph
variable {V ι : Type*}

/-- An `S`-path: a path of `G` whose two ends lie in different classes. The classes are the nonempty
fibres of `s`: `s v = some i` means that `v` is in class `i`, and `s v = none` that `v` is in no
class. Vertices of the classes, called terminals, are allowed in the interior of the path. -/
structure SPath (G : SimpleGraph V) (s : V → Option ι) where
  a : V
  b : V
  walk : G.Walk a b
  isPath : walk.IsPath
  ha : (s a).isSome
  hb : (s b).isSome
  ne : s a ≠ s b

/-- `U` encodes the partition of `V` into `U₀, U₁, …`, where `Uᵢ` is the set of `v` with `U v = i`.
It is admissible if every `S`-path that avoids `U₀` traverses an edge with both ends in the same
`Uᵢ`. -/
def MaderPartition (G : SimpleGraph V) (s : V → Option ι) (U : V → ℕ) : Prop :=
  ∀ P : G.SPath s, (∀ v ∈ P.walk.support, U v ≠ 0) → ∃ d ∈ P.walk.darts, U d.fst = U d.snd

/-- `Bᵢ`: the vertices of `Uᵢ` that are terminals or have a neighbour outside `U₀ ∪ Uᵢ`. -/
def maderB (G : SimpleGraph V) (s : V → Option ι) (U : V → ℕ) (i : ℕ) : Set V :=
  {v | U v = i ∧ ((s v).isSome ∨ ∃ w, G.Adj v w ∧ U w ≠ 0 ∧ U w ≠ i)}

/-- The value `|U₀| + ∑ᵢ ⌊|Bᵢ| / 2⌋` of a partition, where `i` runs over the nonzero values of
`U`. -/
noncomputable def maderValue [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (U : V → ℕ) : ℕ :=
  {v | U v = 0}.ncard + ∑ i ∈ (Finset.univ.image U).erase 0, (G.maderB s U i).ncard / 2

variable {G : SimpleGraph V} {s : V → Option ι} {m : ℕ}

/-- The paths of the family `P` are pairwise vertex-disjoint, ends included. -/
def IsPacking (P : Fin m → G.SPath s) : Prop :=
  ∀ i j, i ≠ j → (P i).walk.support.Disjoint (P j).walk.support

/-- The path has no terminal in its interior. -/
def SPath.Strict (P : G.SPath s) : Prop :=
  ∀ v ∈ P.walk.support, (s v).isSome → v = P.a ∨ v = P.b

/-- **Mader's theorem on disjoint `S`-paths.** There are `m` pairwise disjoint `S`-paths if and only
if every admissible partition has value at least `m`. -/
theorem mader_S_paths [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (m : ℕ) :
    (∃ P : Fin m → G.SPath s, IsPacking P) ↔
      ∀ U : V → ℕ, G.MaderPartition s U → m ≤ G.maderValue s U := by
  sorry

/-- The min-max form: for some `m` there are `m` disjoint `S`-paths, with no terminal in their
interior, and an admissible partition of value `m`. No family of disjoint `S`-paths has more than
`m` members, and no admissible partition has value less than `m`. -/
theorem mader_min_max [Fintype V] (G : SimpleGraph V) (s : V → Option ι) :
    ∃ (m : ℕ) (P : Fin m → G.SPath s) (U : V → ℕ),
      IsPacking P ∧ (∀ j, (P j).Strict) ∧ G.MaderPartition s U ∧ G.maderValue s U = m ∧
      (∀ (k : ℕ) (Q : Fin k → G.SPath s), IsPacking Q → k ≤ m) ∧
      ∀ U' : V → ℕ, G.MaderPartition s U' → m ≤ G.maderValue s U' := by
  sorry

/-- Mader's theorem for paths with no terminal in their interior, both in the packing and in the
condition on the partition. -/
theorem mader_S_paths_strict [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (m : ℕ) :
    (∃ P : Fin m → G.SPath s, (∀ j, (P j).Strict) ∧ IsPacking P) ↔
      ∀ U : V → ℕ, (∀ P : G.SPath s, P.Strict → (∀ v ∈ P.walk.support, U v ≠ 0) →
        ∃ d ∈ P.walk.darts, U d.fst = U d.snd) → m ≤ G.maderValue s U := by
  sorry

/-- **Gallai's theorem on disjoint `T`-paths.** There are `m` pairwise disjoint paths, each with two
different ends in `T` and no other vertex in `T`, if and only if `m ≤ |W| + ∑_K ⌊|K ∩ T| / 2⌋` for
every set `W` of vertices, where `K` runs over the components of `G - W`. -/
theorem gallai_T_paths [Finite V] (G : SimpleGraph V) (T : Set V) (m : ℕ) :
    (∃ (a b : Fin m → V) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (p i).IsPath ∧ a i ∈ T ∧ b i ∈ T ∧ a i ≠ b i ∧
        ∀ v ∈ (p i).support, v ∈ T → v = a i ∨ v = b i) ∧
      ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support) ↔
    ∀ W : Set V, m ≤ W.ncard +
      ∑ᶠ K : (G.induce Wᶜ).ConnectedComponent, (Subtype.val '' K.supp ∩ T).ncard / 2 := by
  sorry

end SimpleGraph
