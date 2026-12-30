/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Hypergraphs and their intersection graphs

Definitions from Section 6 of J. P. Gollin and K. Heuer, *On the infinite Lucchesi–Younger
conjecture I*, arXiv:1909.08373v3. They are repeated in `Challenge.lean`. The hypothesis of
Conjecture 6.2 gives the Helly property, so each hyperedge lies in finitely many maximal cliques of
the intersection graph.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

/-! ### Hypergraphs, after Section 6 of Gollin and Heuer -/

section Definitions

variable {α : Type*} (H : Hypergraph α)

/-- Finite character: no hyperedge contains infinitely many vertices. -/
def FiniteCharacter : Prop := ∀ E ∈ H.edgeSet, E.Finite

/-- A matching: a set of pairwise disjoint hyperedges. -/
def IsMatching (M : Set (Set α)) : Prop := M ⊆ H.edgeSet ∧ M.Pairwise Disjoint

/-- A cover: a set of vertices that meets every hyperedge. -/
def IsCover (A : Set α) : Prop := A ⊆ H.vertexSet ∧ ∀ E ∈ H.edgeSet, ∃ v ∈ E, v ∈ A

/-- An optimal pair: conditions (1)–(4) of the paper. -/
def IsOptimalPair (M : Set (Set α)) (A : Set α) : Prop :=
  IsMatching H M ∧ IsCover H A ∧ A ⊆ ⋃₀ M ∧ ∀ E ∈ M, (E ∩ A).encard = 1

/-- The Kőnig property. -/
def Konig : Prop := ∃ M A, IsOptimalPair H M A

/-- `H[F] = (⋃ F, F)`, the subhypergraph with the hyperedges in `F`. -/
def sub (F : Set (Set α)) : Hypergraph α where
  vertexSet := ⋃₀ F
  edgeSet := F
  subset_vertexSet_of_mem_edgeSet' _ hE := Set.subset_sUnion_of_mem hE

/-- The hypothesis of Conjecture 6.2: every finite subhypergraph has the Kőnig property. -/
def Premise62 : Prop := ∀ F ⊆ H.edgeSet, F.Finite → Konig (sub F)

/-- The intersection graph: its vertices are the hyperedges, and two different hyperedges are
adjacent when they have a common vertex. -/
def intersectionGraph : SimpleGraph H.edgeSet :=
  SimpleGraph.fromRel fun E F => (E.1 ∩ F.1).Nonempty

end Definitions

/-! ### Families of finite sets -/

variable {V : Type u}

/-- The Kőnig property for a family of sets, without reference to the vertices. -/
def EdgeKonig (E : Set (Set V)) : Prop :=
  ∃ (M : Set (Set V)) (A : Set V), M ⊆ E ∧ M.Pairwise Disjoint ∧
    (∀ e ∈ E, (e ∩ A).Nonempty) ∧ A ⊆ ⋃₀ M ∧ ∀ m ∈ M, ∃! v, v ∈ m ∧ v ∈ A

/-- Helly property, also for infinite families: it uses that `e₀` is finite. -/
theorem helly {E : Set (Set V)} (hfin : ∀ e ∈ E, e.Finite) (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F)
    {Q : Set (Set V)} (hQE : Q ⊆ E) (hQ : ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → (e ∩ f).Nonempty)
    {e₀ : Set V} (he₀ : e₀ ∈ Q) : ∃ v ∈ e₀, ∀ e ∈ Q, v ∈ e := by
  have hf : ∀ F ⊆ Q, F.Finite → e₀ ∈ F → ∃ v ∈ e₀, ∀ e ∈ F, v ∈ e := by
    intro F hF hFf he
    obtain ⟨M, A, hM, hMd, hcov, hA, hone⟩ := hK F (hF.trans hQE) hFf
    obtain ⟨v, hv, hvA⟩ := hcov e₀ he
    obtain ⟨m, hm, hvm⟩ := hA hvA
    refine ⟨v, hv, fun e he => ?_⟩
    obtain ⟨w, hw, hwA⟩ := hcov e he
    obtain ⟨m', hm', hwm'⟩ := hA hwA
    have : m = m' := by
      by_contra hne
      exact Set.not_disjoint_iff_nonempty_inter.2 (hQ m (hF (hM hm)) m' (hF (hM hm')) hne)
        (hMd hm hm' hne)
    subst this
    exact (hone m hm).unique ⟨hvm, hvA⟩ ⟨hwm', hwA⟩ ▸ hw
  by_contra hcon
  push Not at hcon
  have : ∀ v, ∃ e, v ∈ e₀ → e ∈ Q ∧ v ∉ e := fun v => by
    by_cases hv : v ∈ e₀
    · obtain ⟨e, he, hve⟩ := hcon v hv
      exact ⟨e, fun _ => ⟨he, hve⟩⟩
    · exact ⟨∅, fun q => absurd q hv⟩
  choose f hf' using this
  obtain ⟨v, hv, hall⟩ := hf (insert e₀ (f '' e₀))
    (Set.insert_subset he₀ (by rintro _ ⟨v, hv, rfl⟩; exact (hf' v hv).1))
    (((hfin e₀ (hQE he₀)).image f).insert e₀) (Set.mem_insert _ _)
  exact (hf' v hv).2 (hall _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem f hv)))

/-- Each member `e` lies in finitely many maximal cliques of the intersection graph. -/
theorem finite_maxCliques {E : Set (Set V)} (hfin : ∀ e ∈ E, e.Finite)
    (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F) (e : E) :
    {K : Set E | (∀ f ∈ K, ∀ g ∈ K, f ≠ g → (f.1 ∩ g.1).Nonempty) ∧
      (∀ L : Set E, (∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f.1 ∩ g.1).Nonempty) → K ⊆ L → K = L) ∧
      e ∈ K}.Finite := by
  refine ((hfin e.1 e.2).image fun v => {f : E | v ∈ f.1}).subset ?_
  rintro K ⟨h1, h2, h3⟩
  obtain ⟨v, hv, hall⟩ := helly hfin hK (Q := Subtype.val '' K)
    (by rintro _ ⟨f, -, rfl⟩; exact f.2)
    (by rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne; exact h1 f hf g hg fun q => hne (by rw [q]))
    (Set.mem_image_of_mem _ h3)
  refine ⟨v, hv, (h2 _ (fun f hf g hg _ => ⟨v, hf, hg⟩) fun f hf => ?_).symm⟩
  exact hall _ (Set.mem_image_of_mem _ hf)

/-- An independent set and a marked partition into cliques give an optimal pair. -/
theorem edgeKonig_of_partition {E : Set (Set V)} (hfin : ∀ e ∈ E, e.Finite)
    (hK : ∀ F ⊆ E, F.Finite → EdgeKonig F) (I : Set E) (𝒞 : Set (Set E))
    (hI : ∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ (e.1 ∩ f.1).Nonempty)
    (h𝒞 : ∀ K ∈ 𝒞, ∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e.1 ∩ f.1).Nonempty)
    (hpart : ∅ ∉ 𝒞 ∧ ∀ e : E, ∃! K, K ∈ 𝒞 ∧ e ∈ K) (hcut : ∀ K ∈ 𝒞, ∃! a, a ∈ K ∧ a ∈ I) :
    EdgeKonig E := by
  have hv : ∀ K : 𝒞, ∃ v, ∀ e ∈ K.1, v ∈ e.1 := by
    rintro ⟨K, hKC⟩
    obtain ⟨a, ⟨ha, -⟩, -⟩ := hcut K hKC
    obtain ⟨v, -, hall⟩ := helly hfin hK (Q := Subtype.val '' K)
      (by rintro _ ⟨f, -, rfl⟩; exact f.2)
      (by rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
          exact h𝒞 K hKC f hf g hg fun q => hne (by rw [q]))
      (Set.mem_image_of_mem _ ha)
    exact ⟨v, fun e he => hall _ (Set.mem_image_of_mem _ he)⟩
  choose v hv using hv
  refine ⟨Subtype.val '' I, Set.range v, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, -, rfl⟩
    exact e.2
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne
    exact Set.disjoint_iff_inter_eq_empty.2
      (Set.not_nonempty_iff_eq_empty.1 (hI e he f hf fun q => hne (by rw [q])))
  · intro e he
    obtain ⟨K, ⟨hK1, hK2⟩, -⟩ := hpart.2 ⟨e, he⟩
    exact ⟨v ⟨K, hK1⟩, hv ⟨K, hK1⟩ _ hK2, Set.mem_range_self _⟩
  · rintro _ ⟨K, rfl⟩
    obtain ⟨a, ⟨ha, haI⟩, -⟩ := hcut K.1 K.2
    exact ⟨a.1, Set.mem_image_of_mem _ haI, hv K a ha⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨K, ⟨hK1, hK2⟩, hu⟩ := hpart.2 e
    refine ⟨v ⟨K, hK1⟩, ⟨hv ⟨K, hK1⟩ e hK2, Set.mem_range_self _⟩, ?_⟩
    rintro _ ⟨hw, L, rfl⟩
    obtain ⟨a, ⟨ha, haI⟩, -⟩ := hcut L.1 L.2
    have : a = e := by
      by_contra hne
      exact hI a haI e he hne ⟨v L, hv L a ha, hw⟩
    subst this
    have : L = ⟨K, hK1⟩ := Subtype.ext (hu L.1 ⟨L.2, ha⟩)
    rw [this]

/-! ### Hypergraphs and families of sets -/

theorem konig_of_edgeKonig {α : Type u} {H : Hypergraph α} (h : EdgeKonig H.edgeSet) :
    Konig H := by
  obtain ⟨M, A, hM, hMd, hcov, hA, hone⟩ := h
  refine ⟨M, A, ⟨hM, hMd⟩, ⟨fun v hv => ?_, fun E hE => ?_⟩, hA, fun E hE => ?_⟩
  · obtain ⟨E, hE, hvE⟩ := hA hv
    exact H.subset_vertexSet_of_mem_edgeSet' (hM hE) hvE
  · obtain ⟨v, hv⟩ := hcov E hE
    exact ⟨v, hv.1, hv.2⟩
  · obtain ⟨v, hv, huniq⟩ := hone E hE
    exact Set.encard_eq_one.2 ⟨v, Set.Subset.antisymm (fun w hw => huniq w hw) (by
      rintro _ rfl
      exact hv)⟩

theorem edgeKonig_of_konig {α : Type u} {H : Hypergraph α} (h : Konig H) :
    EdgeKonig H.edgeSet := by
  obtain ⟨M, A, ⟨hM, hMd⟩, ⟨-, hcov⟩, hA, hone⟩ := h
  refine ⟨M, A, hM, hMd, fun E hE => ?_, hA, fun E hE => ?_⟩
  · obtain ⟨v, hv, hvA⟩ := hcov E hE
    exact ⟨v, hv, hvA⟩
  · obtain ⟨v, hv⟩ := Set.encard_eq_one.1 (hone E hE)
    have hmem : ∀ w, w ∈ E ∩ A ↔ w = v := fun w => by rw [hv, Set.mem_singleton_iff]
    exact ⟨v, (hmem v).2 rfl, fun w hw => (hmem w).1 hw⟩

theorem edgeKonig_premise {α : Type u} {H : Hypergraph α} (h : Premise62 H) :
    ∀ F ⊆ H.edgeSet, F.Finite → EdgeKonig F :=
  fun F hF hfin => edgeKonig_of_konig (h F hF hfin)

end KonigSpecialCases
