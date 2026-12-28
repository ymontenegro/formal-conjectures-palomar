/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.Basic

/-!
# The hypergraph of Ahlswede and Khachatrian

It satisfies the hypothesis of Conjecture 6.3 and does not have the Kőnig property.
-/

@[expose] public section

namespace GollinHeuer

variable {α : Type*} (H : Hypergraph α)

/-- The vertex set of `(V, F)` is that of `H`. -/
@[simp] theorem withEdges_verts (F : Set (Set α)) (hF : F ⊆ H.edgeSet) :
    (withEdges H F hF).vertexSet = H.vertexSet := rfl

@[simp] theorem withEdges_edges (F : Set (Set α)) (hF : F ⊆ H.edgeSet) :
    (withEdges H F hF).edgeSet = F := rfl

/-- The hypergraphs `(V, F)` and `H[F]` are equivalent for the Kőnig property. -/
theorem konig_withEdges_iff_sub (F : Set (Set α)) (hF : F ⊆ H.edgeSet) :
    Konig (withEdges H F hF) ↔ Konig (sub F) := by
  constructor
  · rintro ⟨M, A, hM, hA, hAM, h1⟩
    exact ⟨M, A, hM, ⟨hAM.trans (Set.sUnion_subset_sUnion hM.1), hA.2⟩, hAM, h1⟩
  · rintro ⟨M, A, hM, hA, hAM, h1⟩
    exact ⟨M, A, hM, ⟨hA.1.trans (Set.sUnion_subset fun _ hE =>
      H.subset_vertexSet_of_mem_edgeSet' (hF hE)), hA.2⟩, hAM, h1⟩

theorem ak_finiteCharacter : FiniteCharacter ak := fun _ hE => hE.1

/-- No hyperedge of `ak` is empty. -/
theorem ak_edge_nonempty {E : Set ℕ+} (hE : E ∈ ak.edgeSet) : E.Nonempty := by
  obtain ⟨-, m, hm, -⟩ := hE
  exact ⟨m, hm.1⟩

/-! ### The hypothesis holds -/

/-- The filling element `j` of the hyperedge `i`, always larger than `n`. -/
def pad (n : ℕ) (i : ℕ+) (j : ℕ) : ℕ+ := ⟨n + 1 + Nat.pair i j, by omega⟩

theorem lt_pad (n : ℕ) (i : ℕ+) (j : ℕ) : n < (pad n i j : ℕ) := by
  change n < n + 1 + Nat.pair i j
  omega

theorem pad_inj {n : ℕ} {i i' : ℕ+} {j j' : ℕ} (h : pad n i j = pad n i' j') :
    i = i' ∧ j = j' := by
  have h' : n + 1 + Nat.pair i j = n + 1 + Nat.pair i' j' := congrArg PNat.val h
  have := Nat.pair_eq_pair.mp (Nat.add_left_cancel h')
  exact ⟨PNat.eq this.1, this.2⟩

/-- The hyperedge `{i} ∪ B i`, where `B i` has `i - 1` elements, all larger than `n`. -/
def block (n : ℕ) (i : ℕ+) : Set ℕ+ := insert i (pad n i '' Set.Iio ((i : ℕ) - 1))

theorem block_mem {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) : block n i ∈ ak.edgeSet := by
  have hfin : (pad n i '' Set.Iio ((i : ℕ) - 1)).Finite := (Set.finite_Iio _).image _
  refine ⟨hfin.insert i, i, ⟨Set.mem_insert _ _, ?_⟩, ?_⟩
  · rintro x (rfl | ⟨j, -, rfl⟩)
    · exact le_rfl
    · exact (PNat.coe_lt_coe _ _).mp (hi.trans_lt (lt_pad n i j)) |>.le
  · have hni : i ∉ pad n i '' Set.Iio ((i : ℕ) - 1) := by
      rintro ⟨j, -, hj⟩
      have := lt_pad n i j
      rw [hj] at this
      omega
    rw [block, Set.ncard_insert_of_notMem hni hfin,
      Set.ncard_image_of_injective _ (fun _ _ h => (pad_inj h).2), Set.ncard_Iio_nat]
    have := i.pos
    omega

theorem block_disjoint {n : ℕ} {i i' : ℕ+} (hi : (i : ℕ) ≤ n) (hi' : (i' : ℕ) ≤ n)
    (hne : i ≠ i') : Disjoint (block n i) (block n i') := by
  rw [Set.disjoint_left]
  rintro x (rfl | ⟨j, -, rfl⟩) (h | ⟨j', -, h⟩)
  · exact hne h
  · have := lt_pad n i' j'
    rw [h] at this
    omega
  · have := lt_pad n i j
    rw [h] at this
    omega
  · exact hne (pad_inj h).1.symm

theorem block_inter {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) :
    block n i ∩ {v | (v : ℕ) ≤ n} = {i} := by
  ext x
  constructor
  · rintro ⟨rfl | ⟨j, -, rfl⟩, hx⟩
    · rfl
    · exact absurd hx (not_le.mpr (lt_pad n i j))
  · rintro rfl
    exact ⟨Set.mem_insert _ _, hi⟩

theorem finite_le (n : ℕ) : {v : ℕ+ | (v : ℕ) ≤ n}.Finite :=
  (Set.finite_Iic n).preimage PNat.coe_injective.injOn

theorem ak_premise : Premise63 ak := by
  intro F hF hfin
  have hU : (⋃₀ F).Finite := hfin.sUnion fun E hE => (hF hE).1
  obtain ⟨n, hn⟩ := (hU.image PNat.val).bddAbove
  have hn' : ∀ E ∈ F, ∀ v ∈ E, (v : ℕ) ≤ n := fun E hE v hv =>
    hn ⟨v, ⟨E, hE, hv⟩, rfl⟩
  let A : Set ℕ+ := {v | (v : ℕ) ≤ n}
  let M : Set (Set ℕ+) := block n '' A
  have hM : M ⊆ ak.edgeSet := by
    rintro _ ⟨i, hi, rfl⟩
    exact block_mem hi
  refine ⟨F ∪ M, Set.union_subset hF hM, hfin.union ((finite_le n).image _),
    Set.subset_union_left, M, A, ⟨Set.subset_union_right, ?_⟩, ⟨Set.subset_univ _, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hne
    exact block_disjoint hi hi' fun h => hne (h ▸ rfl)
  · rintro E (hE | ⟨i, hi, rfl⟩)
    · obtain ⟨v, hv⟩ := ak_edge_nonempty (hF hE)
      exact ⟨v, hv, hn' E hE v hv⟩
    · exact ⟨i, Set.mem_insert _ _, hi⟩
  · intro i hi
    exact ⟨block n i, ⟨i, hi, rfl⟩, Set.mem_insert _ _⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [block_inter hi, Set.encard_singleton]

/-! ### `ak` does not have the Kőnig property -/

/-- Every infinite set of vertices contains a hyperedge. -/
theorem exists_edge_subset {W : Set ℕ+} (hW : W.Infinite) : ∃ E ∈ ak.edgeSet, E ⊆ W := by
  obtain ⟨w, hw⟩ := hW.nonempty
  have hW' : (W \ Set.Iic w).Infinite := hW.sdiff (Set.finite_Iic w)
  obtain ⟨t, ht, hcard⟩ := hW'.exists_subset_card_eq ((w : ℕ) - 1)
  have hwt : w ∉ (t : Set ℕ+) := fun h => (ht h).2 (Set.mem_Iic.mpr le_rfl)
  refine ⟨insert w (t : Set ℕ+), ⟨t.finite_toSet.insert w, w, ⟨Set.mem_insert _ _, ?_⟩, ?_⟩, ?_⟩
  · rintro x (rfl | hx)
    · exact le_rfl
    · exact (not_le.mp (ht hx).2).le
  · rw [Set.ncard_insert_of_notMem hwt t.finite_toSet, Set.ncard_coe_finset, hcard]
    have := w.pos
    omega
  · exact Set.insert_subset hw fun x hx => (ht hx).1

theorem ak_not_konig : ¬ Konig ak := by
  rintro ⟨M, A, ⟨hME, hdisj⟩, ⟨-, hcov⟩, hAM, hone⟩
  -- The complement of a cover is finite.
  have hW : Aᶜ.Finite := by
    by_contra h
    obtain ⟨E, hE, hEW⟩ := exists_edge_subset h
    obtain ⟨v, hv, hvA⟩ := hcov E hE
    exact hEW hv hvA
  have hA : A.Infinite := fun h => Set.infinite_univ (by simpa using h.union hW)
  -- The minima of the members of `M` are bounded.
  have hmin : ∀ a ∈ A, ∃ m : ℕ+, (m : ℕ) ≤ Aᶜ.ncard + 1 ∧ ∃ E ∈ M, a ∈ E ∧ IsLeast E m := by
    intro a ha
    obtain ⟨E, hE, haE⟩ := hAM ha
    obtain ⟨hEfin, m, hm, hcard⟩ := hME hE
    refine ⟨m, ?_, E, hE, haE, hm⟩
    have h1 : (E ∩ A).ncard = 1 := by rw [Set.ncard_def, hone E hE]; rfl
    have h2 : (E \ A).ncard ≤ Aᶜ.ncard := Set.ncard_le_ncard (fun x hx => hx.2) hW
    have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard E A hEfin
    omega
  choose! f hf hfE using hmin
  -- Two marks with the same minimum lie in the same hyperedge, so they are equal.
  have hinj : Set.InjOn f A := by
    intro a ha b hb hab
    obtain ⟨E, hE, haE, hEm⟩ := hfE a ha
    obtain ⟨E', hE', hbE', hEm'⟩ := hfE b hb
    have hEE : E = E' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hE hE' hne) hEm.1 (hab ▸ hEm'.1)
    subst hEE
    obtain ⟨c, hc⟩ := Set.encard_eq_one.mp (hone E hE)
    have h1 : a ∈ E ∩ A := ⟨haE, ha⟩
    have h2 : b ∈ E ∩ A := ⟨hbE', hb⟩
    rw [hc] at h1 h2
    exact h1.trans h2.symm
  exact hA (Set.Finite.of_finite_image ((finite_le (Aᶜ.ncard + 1)).subset
    (Set.image_subset_iff.mpr hf)) hinj)

end GollinHeuer
