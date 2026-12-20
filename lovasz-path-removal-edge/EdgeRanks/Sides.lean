/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Rank

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {S D A F W : Set V} {T : Finset V}
variable {m k : ℕ} {v : V}

/-- Every deletion of fewer than r vertices leaves a path between the two
specified sets inside W. A surviving common vertex gives a path of length zero. -/
def Supply (H : SimpleGraph V) (W A S : Set V) (r : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card < r → ∃ a ∈ A, ∃ b ∈ S,
    a ∈ W \ (Z : Set V) ∧ b ∈ W \ (Z : Set V) ∧ RIn H (W \ (Z : Set V)) a b

theorem survives [Finite V] (h : T.card < F.ncard) : ∃ x ∈ F, x ∉ T := by
  refine Set.not_subset.mp (show ¬F ⊆ (T : Set V) from ?_)
  intro he
  have hle := Set.ncard_le_ncard he
  rw [Set.ncard_coe_finset] at hle
  omega

theorem Side.inner [Finite V] (h : Side H S T D)
    (hr : ∀ x, T.card ≤ rank H S k x) (hf : F ⊆ D) (hn : T.card ≤ F.ncard) :
    Supply H (D ∪ (T : Set V)) (T : Set V) F T.card := by
  intro Z hz
  obtain ⟨a, ha, haz⟩ := survives (hz.trans_le hn)
  obtain ⟨s, hs, _, hp⟩ := hasRank_of_le (hr a) Z hz haz
  let U := (D ∪ (T : Set V)) \ (Z : Set V)
  have hau : a ∈ U := ⟨.inl (hf ha), haz⟩
  by_contra hno
  let L := {v ∈ D | RIn H U a v}
  have hcl : ∀ u ∈ L, ∀ v, u ∈ (Z : Set V)ᶜ → v ∈ (Z : Set V)ᶜ → H.Adj u v → v ∈ L := by
    intro u hu v _ hv he
    have hw := h.2.2.2 u hu.1 v he
    have hvu : v ∈ U := ⟨hw, hv⟩
    have hr' := hu.2.tail (hu.2.mem_of_mem hau) hvu he
    exact ⟨hw.resolve_right (fun ht => hno ⟨v, ht, a, ha, hvu, hau, hr'.symm⟩), hr'⟩
  exact Set.disjoint_left.mp h.2.1
    (RIn.closed L hcl (show a ∈ L from ⟨hf ha, RIn.rfl'⟩) hp).1 hs

/-- The maximal weak side forces one extra path on the side containing S.
If a small cut blocks all starts, enlarge D by all starts and everything
reachable from them outside the cut on the S side. -/
theorem MaxSide.outer [Fintype V] (h : MaxSide H S T D)
    (hv : v ∉ D) (hvt : v ∉ T) :
    Supply H Dᶜ (insert v (T : Set V)) S (T.card + 1) := by
  intro Z hz
  let E := insert v (T : Set V)
  have he : E ⊆ Dᶜ :=
    Set.insert_subset hv (fun _ ht hd => h.1.2.2.1 hd ht)
  have hn : Z.card < E.ncard := by
    unfold E
    rw [Set.ncard_insert_of_notMem hvt, Set.ncard_coe_finset]
    exact hz
  obtain ⟨w, hw, hwz⟩ := survives hn
  let U := Dᶜ \ (Z : Set V)
  let B := {u | ∃ a ∈ E, a ∈ U ∧ RIn H U a u}
  let L := Z.filter (fun z => z ∉ D)
  have hb : B ⊆ U := by
    rintro _ ⟨_, _, ha, hr⟩
    exact hr.mem_of_mem ha
  have hw' : w ∈ B := ⟨w, hw, ⟨he hw, hwz⟩, RIn.rfl'⟩
  have hl : L.card ≤ T.card :=
    (Finset.card_filter_le _ _).trans (Nat.le_of_lt_succ hz)
  have hlt : D.ncard < (D ∪ B).ncard :=
    Set.ncard_lt_ncard ⟨Set.subset_union_left, fun he' => (he hw) (he' (.inr hw'))⟩
  by_contra hno
  apply hlt.not_ge
  refine h.2 L (D ∪ B) hl ⟨⟨w, .inr hw'⟩, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro s (hd | ⟨a, ha, hau, hp⟩) hs
    · exact Set.disjoint_left.mp h.1.2.1 hd hs
    · exact hno ⟨a, ha, s, hs, hau, hp.mem_of_mem hau, hp⟩
  · intro u hu hu'
    obtain ⟨hz', hd⟩ := Finset.mem_filter.mp hu'
    exact (hb (hu.resolve_left hd)).2 hz'
  · intro u hu z huz
    by_cases hd : z ∈ D
    · exact .inl (.inl hd)
    by_cases hz' : z ∈ Z
    · exact .inr (Finset.mem_filter.mpr ⟨hz', hd⟩)
    have hzu : z ∈ U := ⟨hd, hz'⟩
    left; right
    rcases hu with hu | ⟨a, ha, hau, hp⟩
    · exact ⟨z, .inr ((h.1.2.2.2 u hu z huz).resolve_left hd), hzu, RIn.rfl'⟩
    · exact ⟨a, ha, hau, hp.tail (hp.mem_of_mem hau) hzu huz⟩

/-- A fan at v reduces to disjoint paths from its neighbors in H minus v.
This handles v outside S. Inside S the rank is already maximal. -/
theorem fan_supply (hr : HasRank H S v m) (hv : v ∉ S) :
    Supply H {v}ᶜ (H.neighborSet v) S m := by
  intro Z hz
  let T := Z.erase v
  have ht : T.card < m := Finset.card_erase_le.trans_lt hz
  obtain ⟨s, hs, hst, hp⟩ := hr T ht (Finset.notMem_erase _ _)
  let U := ({v} : Set V)ᶜ \ (Z : Set V)
  have mem (a : V) (ha : a ≠ v) (ht : a ∉ T) : a ∈ U :=
    ⟨ha, fun hz => ht (Finset.mem_erase.mpr ⟨ha, hz⟩)⟩
  have hsu := mem s (fun e => hv (e ▸ hs)) hst
  let L := {u ∈ U | RIn H U s u}
  by_contra hn
  have hcl : ∀ a ∈ L, ∀ b, a ∈ (T : Set V)ᶜ → b ∈ (T : Set V)ᶜ → H.Adj a b → b ∈ L := by
    intro a ha b _ hb he
    have hne : b ≠ v := by
      rintro rfl
      exact hn ⟨a, he.symm, s, hs, ha.1, hsu, ha.2.symm⟩
    have hbu := mem b hne hb
    exact ⟨hbu, ha.2.tail ha.1 hbu he⟩
  exact (RIn.closed L hcl (show s ∈ L from ⟨hsu, RIn.rfl'⟩) hp.symm).1.1 rfl

end LovaszPathRemoval.Edge
