/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.StronglyMaximal
public import KonigCases.MaxChains
public import KonigCases.Chordal
public import KonigCases.Hypergraph

/-!
# Three cases of Conjecture 6.2

They are stated for families of finite sets. `Solution.lean` states them for hypergraphs.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {V : Type u}

/-- Two members meet exactly when they are incomparable for the order `o`. -/
theorem edgeKonig_incomparability (E : Set (Set V)) (hfin : ∀ e ∈ E, e.Finite)
    (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F) (o : PartialOrder E)
    (hr : ∀ e f : E, e ≠ f → ((e.1 ∩ f.1).Nonempty ↔ ¬ o.le e f ∧ ¬ o.le f e)) :
    EdgeKonig E := by
  obtain ⟨C, 𝒜, h1, h2, h3, h4⟩ := @chain_partition E o fun e =>
    (finite_maxCliques hfin hK e).subset fun K hK => by
      have anti : ∀ L : Set E, IsAntichain o.le L ↔
          ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f.1 ∩ g.1).Nonempty := fun L =>
        ⟨fun h f hf g hg hne => (hr f g hne).2 ⟨h hf hg hne, h hg hf hne.symm⟩,
          fun h f hf g hg hne => ((hr f g hne).1 (h f hf g hg hne)).1⟩
      exact ⟨(anti K).1 hK.1.1, fun L hL hKL => hK.1.2 ((anti L).2 hL) hKL, hK.2⟩
  refine edgeKonig_of_partition hfin hK C 𝒜 (fun e he f hf hne hm => ?_)
    (fun K hK e he f hf hne => (hr e f hne).2 ⟨h2 K hK he hf hne, h2 K hK hf he hne.symm⟩) h3 h4
  have := (hr e f hne).1 hm
  exact (h1 he hf hne).elim this.1 this.2

/-- Two members meet exactly when they are comparable for the order `o`. -/
theorem edgeKonig_comparability (E : Set (Set V)) (hfin : ∀ e ∈ E, e.Finite)
    (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F) (o : PartialOrder E)
    (hr : ∀ e f : E, e ≠ f → ((e.1 ∩ f.1).Nonempty ↔ o.le e f ∨ o.le f e)) :
    EdgeKonig E := by
  obtain ⟨A, 𝒞, h1, h2, h3, h4⟩ := @antichain_partition E o fun e =>
    (finite_maxCliques hfin hK e).subset fun K hK => by
      have ch : ∀ L : Set E, IsChain o.le L ↔
          ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f.1 ∩ g.1).Nonempty := fun L =>
        ⟨fun h f hf g hg hne => (hr f g hne).2 (h hf hg hne),
          fun h f hf g hg hne => (hr f g hne).1 (h f hf g hg hne)⟩
      exact ⟨(ch K).1 hK.1.1, fun L hL hKL => hK.1.2 ((ch L).2 hL) hKL, hK.2⟩
  refine edgeKonig_of_partition hfin hK A 𝒞 (fun e he f hf hne hm => ?_)
    (fun K hK e he f hf hne => (hr e f hne).2 (h2 K hK he hf hne)) h3 h4
  exact ((hr e f hne).1 hm).elim (h1 he hf hne) (h1 hf he hne.symm)

/-- The intersection graph is chordal. -/
theorem edgeKonig_chordal (E : Set (Set V)) (hfin : ∀ e ∈ E, e.Finite)
    (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F)
    (hG : ∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g
      SimpleGraph.fromRel fun e f : E => (e.1 ∩ f.1).Nonempty)) :
    EdgeKonig E := by
  have adj : ∀ e f : E, (SimpleGraph.fromRel fun e f : E => (e.1 ∩ f.1).Nonempty).Adj e f ↔
      e ≠ f ∧ (e.1 ∩ f.1).Nonempty := fun e f => by
    rw [SimpleGraph.fromRel_adj, Set.inter_comm f.1 e.1, or_self]
  have cl : ∀ L : Set E, (SimpleGraph.fromRel fun e f : E => (e.1 ∩ f.1).Nonempty).IsClique L ↔
      ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f.1 ∩ g.1).Nonempty := fun L =>
    ⟨fun h f hf g hg hne => ((adj f g).1 (h hf hg hne)).2,
      fun h f hf g hg hne => (adj f g).2 ⟨hne, h f hf g hg hne⟩⟩
  obtain ⟨I, 𝒞, h1, h2, h3, h4⟩ := chordal_partition hG fun e =>
    (finite_maxCliques hfin hK e).subset fun K hK =>
      ⟨(cl K).1 hK.1.prop, fun L hL hKL => hK.1.eq_of_subset ((cl L).2 hL) hKL, hK.2⟩
  exact edgeKonig_of_partition hfin hK I 𝒞
    (fun e he f hf hne hm => h1 he hf hne ((adj e f).2 ⟨hne, hm⟩))
    (fun K hK => (cl K).1 (h2 K hK)) h3 h4

end KonigSpecialCases
