/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Access

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {F C U D : Set V} {T : Finset V}
variable {L : V → Set V} {f : V → V} {R : Finset (V × V)} {M : V → V → Set V}

/-- The internal route for every requested pair survives the detour.
U is the set of all reserved vertices. -/
structure Network (H : SimpleGraph V) (F C U : Set V) (R : Finset (V × V))
    (M : V → V → Set V) : Prop where
  endpoints : ∀ a b, (a,b) ∈ R → a ∈ U ∧ b ∈ U
  avoid : ∀ a ∈ U, a ∉ C
  loc : ∀ a b, (a,b) ∈ R → M a b ⊆ F
  join : ∀ a b, (a,b) ∈ R → Join H (M a b) a b
  reserve : ∀ a b, (a,b) ∈ R → ∀ z ∈ M a b, z ∈ U → z = a ∨ z = b
  meet : ∀ a b c d, (a,b) ∈ R → (c,d) ∈ R → (a,b) ≠ (c,d) →
    ∀ z ∈ M a b, z ∈ M c d → z ∈ U

theorem Network.repairs (n : Network H F C U R M) : Repairs H F C R := by
  refine ⟨M, fun a b h => ⟨n.avoid a (n.endpoints a b h).1, n.avoid b (n.endpoints a b h).2,
    n.loc a b h, n.join a b h⟩, ?_⟩
  intro a b c d h h' hsep
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hu := n.meet _ _ _ _ h h' (fun e => hsep.1 (congrArg Prod.fst e)) z hz hz'
  have h1 := n.reserve a b h _ hz hu
  have h2 := n.reserve c d h' _ hz' hu
  unfold Apart at hsep
  grind

theorem Network.cross (n : Network H F C U R M)
    (h : Access H D F T f L) (ht : ∀ i ∈ T, f i ∈ U)
    {i a b : V} (hi : i ∈ T) (hr : (a,b) ∈ R)
    (ha : f i ≠ a) (hb : f i ≠ b) :
    Disjoint (L i) (M a b) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have he := h.ends i hi z hz (n.loc _ _ hr hz')
  subst z
  exact (n.reserve _ _ hr _ hz' (ht i hi)).elim ha hb

/-- Combining the incoming paths with all ordered pairs of their tips gives
the repairs used by every center outside D and the cut. -/
theorem Network.pairs (n : Network H F C U R M)
    (h : Access H D F T f L) (ht : ∀ i ∈ T, f i ∈ U) (hf : F ⊆ D)
    (hc : C ⊆ F) (hd : D ⊆ (T : Set V)ᶜ)
    (hr : ∀ i ∈ T, ∀ j ∈ T, (f i, f j) ∈ R) :
    Repairs H (D ∪ (T : Set V)) C (T ×ˢ T) := by
  let K (i j) := (L i ∪ M (f i) (f j)) ∪ L j
  have sub (i) (hi : i ∈ T) : L i ⊆ D ∪ (T : Set V) :=
    (h.loc i hi).trans (Set.insert_subset (.inr hi) Set.subset_union_left)
  have out (i) (hi : i ∈ T) : i ∉ C := fun hu => hd (hf (hc hu)) hi
  refine ⟨K, ?_, ?_⟩
  · intro i j hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hp := hr i hi j hj
    have hm : M (f i) (f j) ⊆ D ∪ (T : Set V) :=
      (n.loc _ _ hp).trans (hf.trans Set.subset_union_left)
    exact ⟨out _ hi, out _ hj, Set.union_subset (Set.union_subset (sub i hi) hm) (sub j hj),
      ((h.join _ hi).merge (n.join _ _ hp)).merge (h.join _ hj).flip⟩
  intro i j a b hij hab sep
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hia, hib, hja, hjb⟩ := sep
  have ia := h.inj hi ha hia
  have ib := h.inj hi hb hib
  have ja := h.inj hj ha hja
  have jb := h.inj hj hb hjb
  have p := hr i hi j hj
  have q := hr a ha b hb
  have hm : Disjoint (M (f i) (f j)) (M (f a) (f b)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hu := n.meet _ _ _ _ p q (fun e => ia (congrArg Prod.fst e)) z hz hz'
    have h1 := n.reserve _ _ p _ hz hu
    have h2 := n.reserve _ _ q _ hz' hu
    grind
  unfold K
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨⟨⟨h.sep i hi a ha hia, (n.cross h ht ha p ia.symm ja.symm).symm⟩, h.sep j hj a ha hja⟩,
    ⟨⟨n.cross h ht hi q ia ib, hm⟩, n.cross h ht hj q ja jb⟩⟩,
    ⟨⟨h.sep i hi b hb hib, (n.cross h ht hb p ib.symm jb.symm).symm⟩, h.sep j hj b hb hjb⟩⟩

end LovaszPathRemoval.Edge
