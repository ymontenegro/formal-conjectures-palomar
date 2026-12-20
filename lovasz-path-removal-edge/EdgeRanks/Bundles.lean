/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Sides

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {A S U W : Set V} {n k : ℕ} {x y : V}

def Join (H : SimpleGraph V) (W : Set V) (x y : V) : Prop :=
  x ∈ W ∧ y ∈ W ∧ RIn H W x y

theorem Join.flip (h : Join H W x y) : Join H W y x := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Join.weaken (h : Join H W x y) (hw : W ⊆ U) : Join H U x y :=
  ⟨hw h.1, hw h.2.1, h.2.2.mono hw⟩

theorem Join.merge {z : V} (h : Join H W x y) (h' : Join H U y z) :
    Join H (W ∪ U) x z :=
  ⟨.inl h.1, .inr h'.2.1, (h.2.2.mono Set.subset_union_left).trans
    (h'.2.2.mono Set.subset_union_right)⟩

theorem Join.to_walk (h : Join H W x y) :
    ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ W :=
  exists_walk_of_rIn h.1 h.2.2

def Separated {ι : Type*} (C : ι → Set V) : Prop :=
  ∀ i j, i ≠ j → Disjoint (C i) (C j)

def Bundle (H : SimpleGraph V) (W A S : Set V) (n : ℕ) : Prop :=
  ∃ C : Fin n → Set V, Separated C ∧ ∀ i, C i ⊆ W ∧ ∃ a ∈ A, ∃ b ∈ S, Join H (C i) a b

/-- A disjoint family indexed by a set of the same size as the initial side. -/
def Threads (H : SimpleGraph V) (W A S : Set V) : Prop :=
  ∃ C : A → Set V, Separated C ∧ ∀ i, C i ⊆ W ∧ ∃ b ∈ S, Join H (C i) i.val b

theorem Bundle.threads [Finite V] (h : Bundle H W A S n) (hc : A.ncard = n) :
    Threads H W A S := by
  obtain ⟨C, hd, hh⟩ := h
  choose a ha b hb hj using fun i => (hh i).2
  let f (i : Fin n) : A := ⟨a i, ha i⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have h' : a i = a j := congrArg Subtype.val he
    exact Set.disjoint_left.mp (hd i j hn) (hj i).1 (h'.symm ▸ (hj j).1)
  let _ := Fintype.ofFinite A
  have hn : Fintype.card (Fin n) = Fintype.card A := by
    rw [Fintype.card_fin, ← hc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hsur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hn⟩
  let e := Equiv.ofBijective f hsur
  refine ⟨fun i => C (e.symm i), fun i j hne => hd _ _ (e.symm.injective.ne hne),
    fun i => ⟨(hh _).1, b (e.symm i), hb _, ?_⟩⟩
  have he : a (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
  rw [← he]
  exact hj _

theorem Separated.survives {ι : Type*} [Fintype ι] {C : ι → Set V} (h : Separated C)
    {Z : Finset V} (hz : Z.card < Fintype.card ι) : ∃ i, Disjoint (C i) (Z : Set V) := by
  by_contra! hn
  choose f hf hg using fun i => Set.not_disjoint_iff.mp (hn i)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (h i j hne) (hf i) (he.symm ▸ hf j)
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Z) f
    (fun i _ => hg i) hi.injOn
  rw [Finset.card_univ] at hc
  omega

/-- Each branch omits the center x, so any surviving branch can be prefixed
by its edge from x. The argument is vacuous for zero branches. -/
theorem Bundle.hasRank (h : Bundle H {x}ᶜ (H.neighborSet x) S n) :
    HasRank H S x n := by
  obtain ⟨C, hd, hh⟩ := h
  intro Z hz hx
  obtain ⟨i, hi⟩ := hd.survives (Z := Z) (by simpa using hz)
  obtain ⟨_, a, ha, b, hb, hj⟩ := hh i
  have hs : C i ⊆ (Z : Set V)ᶜ := fun _ h => Set.disjoint_left.mp hi h
  exact ⟨b, hb, hs hj.2.1, (RIn.single hx (hs hj.1) ha).trans (hj.2.2.mono hs)⟩

/-- A walk in an induced graph gives a certificate in the ambient vertex type. -/
theorem induced_join {a b : W} (p : (H.induce W).Walk a b) :
    Join H (Subtype.val '' {z | z ∈ p.support}) a.val b.val := by
  have key (z : W) (hz : z ∈ p.support) :
      z.val ∈ Subtype.val '' {z | z ∈ p.support} := ⟨z, hz, rfl⟩
  refine ⟨key _ p.start_mem_support, key _ p.end_mem_support, ?_⟩
  suffices ∀ (a b : W) (p : (H.induce W).Walk a b) (L : Set V),
      (∀ z ∈ p.support, z.val ∈ L) → RIn H L a.val b.val from this _ _ p _ key
  intro a b p
  induction p with
  | nil => exact fun _ _ => RIn.rfl'
  | @cons u v w he p ih =>
    intro L hs
    have hw (z) (hz : z ∈ p.support) := hs z (by simp [hz])
    exact (RIn.single (hs u (by simp)) (hw v p.start_mem_support) he).trans (ih L hw)

end LovaszPathRemoval.Edge
