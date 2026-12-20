/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Cuts

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {S D : Set V} {k m : ℕ} {v : V}

def Reaches (H : SimpleGraph V) (S : Set V) (T : Finset V) (v : V) : Prop :=
  ∃ z ∈ S, z ∉ T ∧ RIn H (T : Set V)ᶜ v z

/-- A rank of at least m means every deletion of fewer than m other vertices
leaves a route from v to a surviving core vertex. -/
def HasRank (H : SimpleGraph V) (S : Set V) (v : V) (m : ℕ) : Prop :=
  ∀ T : Finset V, T.card < m → v ∉ T → Reaches H S T v

noncomputable def rank (H : SimpleGraph V) (S : Set V) (k : ℕ) (v : V) : ℕ :=
  Nat.findGreatest (HasRank H S v) k

theorem hasRank_zero : HasRank H S v 0 :=
  fun _ ht => (Nat.not_lt_zero _ ht).elim

theorem rank_le : rank H S k v ≤ k := Nat.findGreatest_le _

theorem hasRank_rank : HasRank H S v (rank H S k v) :=
  Nat.findGreatest_spec (Nat.zero_le k) hasRank_zero

theorem rank_ge (hm : m ≤ k) (h : HasRank H S v m) : m ≤ rank H S k v :=
  Nat.le_findGreatest hm h

theorem hasRank_of_le (h : m ≤ rank H S k v) : HasRank H S v m :=
  fun T ht => hasRank_rank T (ht.trans_le h)

theorem rank_core (hv : v ∈ S) : rank H S k v = k :=
  le_antisymm rank_le (rank_ge le_rfl fun _ _ ht => ⟨v, hv, ht, RIn.rfl'⟩)

theorem rank_witness (hr : rank H S k v = m) (hm : m < k) :
    ∃ T : Finset V, T.card = m ∧ v ∉ T ∧ ¬ Reaches H S T v := by
  have hn : ¬ HasRank H S v (m+1) := by
    intro h
    have hle := rank_ge (show m+1 ≤ k from hm) h
    omega
  unfold HasRank at hn
  push Not at hn
  obtain ⟨T, ht, hv, hu⟩ := hn
  have he : ¬ T.card < m := fun h => hu (hasRank_of_le hr.ge T h hv)
  exact ⟨T, by omega, hv, hu⟩

theorem stable_of_induce [Fintype S] (hc : (H.induce S).IsKConnected k) :
    StableAt H S k := by
  intro T ht x hx hxt y hy hyt
  let U := T.subtype (· ∈ S)
  have hu : U.card < k := lt_of_le_of_lt
    (Finset.card_le_card_of_injOn Subtype.val (fun _ h => Finset.mem_subtype.mp h)
      Subtype.val_injective.injOn) ht
  have hr := isKConnected_rIn hc hu (u := ⟨x,hx⟩) (v := ⟨y,hy⟩)
    (by simp [U, hxt]) (by simp [U, hyt])
  suffices ∀ a b : S, RIn (H.induce S) (U : Set S)ᶜ a b →
      RIn H (S \ (T : Set V)) a.val b.val from this _ _ hr
  intro a b h
  have hmem (a : S) (ha : a ∈ (U : Set S)ᶜ) : a.val ∈ S \ (T : Set V) :=
    ⟨a.property, fun h => ha (Finset.mem_subtype.mpr h)⟩
  induction h with
  | refl => exact RIn.rfl'
  | tail _ he ih => exact ih.tail (hmem _ he.1) (hmem _ he.2.1) he.2.2

theorem full_rank_connected [Fintype V] (hc : k < Fintype.card V)
    (hs : StableAt H S k) (hr : ∀ x, k ≤ rank H S k x) : H.IsKConnected k := by
  refine ⟨hc, fun T ht => connected_of_rIn (nonempty_compl (ht.trans hc)) ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, hat, hxa⟩ := hasRank_of_le (hr x) T ht hx
  obtain ⟨b, hb, hbt, hyb⟩ := hasRank_of_le (hr y) T ht hy
  have hab := hs T ht a ha hat b hb hbt
  exact hxa.trans ((hab.mono fun _ h => h.2).trans hyb.symm)

def Side (H : SimpleGraph V) (S : Set V) (T : Finset V) (D : Set V) : Prop :=
  D.Nonempty ∧ Disjoint D S ∧ D ⊆ (T : Set V)ᶜ ∧
    ∀ v ∈ D, ∀ w, H.Adj v w → w ∈ D ∨ w ∈ T

theorem Side.blocked {T : Finset V} (h : Side H S T D) (hv : v ∈ D) :
    ¬ Reaches H S T v := by
  rintro ⟨w, hw, _, hr⟩
  exact Set.disjoint_left.mp h.2.1
    (RIn.closed D (fun a ha b _ hb he => (h.2.2.2 a ha b he).resolve_right hb) hv hr) hw

theorem Side.upper {T : Finset V} (h : Side H S T D) (hv : v ∈ D) :
    rank H S k v ≤ T.card :=
  le_of_not_gt fun ht => h.blocked hv (hasRank_rank T ht (h.2.2.1 hv))

theorem side_of_min (hr : rank H S k v = m) (hm : m < k) :
    ∃ (T : Finset V) (D : Set V), T.card = m ∧ Side H S T D := by
  obtain ⟨T, ht, hv, hn⟩ := rank_witness hr hm
  let D := {z | RIn H (T : Set V)ᶜ v z}
  refine ⟨T, D, ht, ⟨v, RIn.rfl'⟩, Set.disjoint_left.mpr ?_,
    fun _ h => RIn.mem_of_mem h hv, fun a ha b he => ?_⟩
  · exact fun z hz hs => hn ⟨z, hs, RIn.mem_of_mem hz hv, hz⟩
  · by_cases h : b ∈ T
    · exact .inr h
    · exact .inl (RIn.tail ha (RIn.mem_of_mem ha hv) h he)

def MaxSide (H : SimpleGraph V) (S : Set V) (T : Finset V) (D : Set V) : Prop :=
  Side H S T D ∧ ∀ (Z : Finset V) (U : Set V), Z.card ≤ T.card → Side H S Z U →
    U.ncard ≤ D.ncard

theorem maximal_side [Fintype V] (hr : rank H S k v = m) (hm : m < k)
    (hmin : ∀ x, m ≤ rank H S k x) :
    ∃ (T : Finset V) (D : Set V), T.card = m ∧ MaxSide H S T D ∧
      ∀ x ∈ D, rank H S k x = m := by
  let p (D : Set V) := ∃ T : Finset V, T.card ≤ m ∧ Side H S T D
  obtain ⟨T, D, ht, hd⟩ := side_of_min hr hm
  let A := Finset.univ.filter p
  have mem (W : Set V) : W ∈ A ↔ p W := by simp [A]
  obtain ⟨U, hu, hu'⟩ := Finset.exists_max_image A Set.ncard ⟨D, (mem D).mpr ⟨T, ht.le, hd⟩⟩
  obtain ⟨Z, hz, hs⟩ := (mem U).mp hu
  obtain ⟨x, hx⟩ := hs.1
  exact ⟨Z, U, le_antisymm hz ((hmin x).trans (hs.upper hx)), ⟨hs,
    fun L W hl hw => hu' W ((mem W).mpr ⟨L, hl.trans hz, hw⟩)⟩,
    fun a ha => le_antisymm ((hs.upper ha).trans hz) (hmin a)⟩

end LovaszPathRemoval.Edge
