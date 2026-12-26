/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# Definitions

`SPath`, `MaderPartition`, `maderB`, `maderValue`, `IsPacking` and `SPath.Strict` are the
definitions of `Challenge.lean`. The other definitions are used in the proofs.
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

/-- The edges used by a family of paths. -/
def packingEdges (P : Fin m → G.SPath s) : Set (Sym2 V) :=
  {e | ∃ j, e ∈ (P j).walk.edges}

/-- Give `x` a new class of its own and keep the other classes, with their labels wrapped in `some`.
If `x` is a terminal, its class is split into `{x}` and the rest: `𝒮'` in the notes of Schrijver. -/
def splitLabel [DecidableEq V] (s : V → Option ι) (x : V) : V → Option (Option ι) :=
  fun v => if v = x then some none else (s v).map some

/-- Set the label of `u` to `some i` and keep the other labels. In the exchange step `u` is not a
terminal, so it is added to class `i`: `𝒮''` in the notes of Schrijver. -/
abbrev addLabel [DecidableEq V] (s : V → Option ι) (u : V) (i : ι) : V → Option ι :=
  Function.update s u (some i)

/-- Every element of `T` forms a class of its own. -/
noncomputable def singletonLabel (T : Set V) : V → Option V :=
  open Classical in fun v => if v ∈ T then some v else none

/-- The value `|W| + ∑_K ⌊|K ∩ T| / 2⌋`, where `K` runs over the components of `G - W`. -/
noncomputable def gallaiValue [Finite V] (G : SimpleGraph V) (T W : Set V) : ℕ :=
  W.ncard + ∑ᶠ K : (G.induce Wᶜ).ConnectedComponent, (Subtype.val '' K.supp ∩ T).ncard / 2

/-! ### Statements passed between files -/

/-- The hard direction of Gallai's theorem, proved in `Mader/Gallai.lean`. -/
def GallaiStatement [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ (T : Set V) (m : ℕ), (∀ W : Set V, m ≤ G.gallaiValue T W) →
    ∃ P : Fin m → G.SPath (singletonLabel T), IsPacking P

/-- The exchange step, proved in `Mader/Exchange.lean`. The path `P j₀` joins two vertices `x`, `y`
of class `i` and contains the nonterminal `u`. -/
def ExchangeStatement [Finite V] [DecidableEq V] (G : SimpleGraph V) (s : V → Option ι) : Prop :=
  ∀ (m : ℕ) (x y u : V) (i : ι), x ≠ y → s x = some i → s y = some i → s u = none →
    ∀ (P : Fin m → G.SPath (splitLabel s x)), IsPacking P → (∀ j, (P j).Strict) →
    ∀ j₀ : Fin m, ((P j₀).a = x ∧ (P j₀).b = y ∨ (P j₀).a = y ∧ (P j₀).b = x) →
      u ∈ (P j₀).walk.support →
    (∃ Q : Fin m → G.SPath (addLabel s u i), IsPacking Q) →
    ∃ R : Fin m → G.SPath s, IsPacking R

end SimpleGraph
