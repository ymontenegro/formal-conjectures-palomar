/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Descent
public import Mader.Exchange
public import Mader.Gallai

/-!
# Mader's theorem on disjoint `S`-paths

The statements of `Challenge.lean`, with proofs from the library `Mader`.
-/

public section

namespace SimpleGraph
variable {V ι : Type*}

/-- **Mader's theorem on disjoint `S`-paths.** There are `m` pairwise disjoint `S`-paths if and only
if every admissible partition has value at least `m`. -/
theorem mader_S_paths [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (m : ℕ) :
    (∃ P : Fin m → G.SPath s, IsPacking P) ↔
      ∀ U : V → ℕ, G.MaderPartition s U → m ≤ G.maderValue s U :=
  ⟨fun ⟨_, hP⟩ _ hU => IsPacking.le_maderValue hP hU,
    exists_packing_of_minGe (fun _ G _ => exists_packing_of_gallai (gallai_S_paths G))
      fun _ G s => exchange G s⟩

/-- The min-max form: for some `m` there are `m` disjoint `S`-paths, with no terminal in their
interior, and an admissible partition of value `m`. No family of disjoint `S`-paths has more than
`m` members, and no admissible partition has value less than `m`. -/
theorem mader_min_max [Fintype V] (G : SimpleGraph V) (s : V → Option ι) :
    ∃ (m : ℕ) (P : Fin m → G.SPath s) (U : V → ℕ),
      IsPacking P ∧ (∀ j, (P j).Strict) ∧ G.MaderPartition s U ∧ G.maderValue s U = m ∧
      (∀ (k : ℕ) (Q : Fin k → G.SPath s), IsPacking Q → k ≤ m) ∧
      ∀ U' : V → ℕ, G.MaderPartition s U' → m ≤ G.maderValue s U' := by
  classical
  have hne : ∃ n, ∃ U : V → ℕ, G.MaderPartition s U ∧ G.maderValue s U = n :=
    ⟨_, _, maderPartition_zero, rfl⟩
  obtain ⟨U, hU, hval⟩ := Nat.find_spec hne
  have hmin : ∀ U' : V → ℕ, G.MaderPartition s U' → Nat.find hne ≤ G.maderValue s U' :=
    fun U' hU' => Nat.find_min' hne ⟨U', hU', rfl⟩
  obtain ⟨P₀, hP₀⟩ := (mader_S_paths G s _).2 hmin
  obtain ⟨P, hP, hstr, -⟩ := IsPacking.exists_strict hP₀
  exact ⟨_, P, U, hP, hstr, hU, hval, fun k Q hQ => hval ▸ hQ.le_maderValue hU, hmin⟩

/-- Mader's theorem for paths with no terminal in their interior, both in the packing and in the
condition on the partition. -/
theorem mader_S_paths_strict [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (m : ℕ) :
    (∃ P : Fin m → G.SPath s, (∀ j, (P j).Strict) ∧ IsPacking P) ↔
      ∀ U : V → ℕ, (∀ P : G.SPath s, P.Strict → (∀ v ∈ P.walk.support, U v ≠ 0) →
        ∃ d ∈ P.walk.darts, U d.fst = U d.snd) → m ≤ G.maderValue s U := by
  simp only [← maderPartition_iff_strict]
  rw [← mader_S_paths]
  refine ⟨fun ⟨P, _, hP⟩ => ⟨P, hP⟩, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨Q, hQ, hstr, -⟩ := IsPacking.exists_strict (P := P) hP
  exact ⟨Q, hstr, hQ⟩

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
  classical
  have hT : ∀ v, (singletonLabel T v).isSome ↔ v ∈ T := by
    intro v
    by_cases h : v ∈ T <;> simp [singletonLabel, h]
  constructor
  · rintro ⟨a, b, p, hp, hd⟩
    exact (gallai_iff G T m).1 ⟨fun i => ⟨a i, b i, p i, (hp i).1, (hT _).2 (hp i).2.1,
      (hT _).2 (hp i).2.2.1, by simp [singletonLabel, (hp i).2.1, (hp i).2.2.1, (hp i).2.2.2.1]⟩,
      hd⟩
  · intro h
    obtain ⟨P₀, hP₀⟩ := (gallai_iff G T m).2 h
    obtain ⟨P, hP, hstr, -⟩ := IsPacking.exists_strict hP₀
    exact ⟨fun i => (P i).a, fun i => (P i).b, fun i => (P i).walk, fun i => ⟨(P i).isPath,
      (hT _).1 (P i).ha, (hT _).1 (P i).hb, fun e => (P i).ne (congrArg _ e),
      fun v hv hvT => hstr i v hv ((hT v).2 hvT)⟩, hP⟩

end SimpleGraph
