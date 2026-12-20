/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Ear

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable {A : Set V} {x y c : V}

/-- Closing a simple path by a new common neighbour gives a robust set.
This also covers the case when the two endpoints coincide. -/
theorem robust_close (P : G.Walk x y) (hp : P.IsPath) (hc : c ∉ P.support)
    (hx : G.Adj x c) (hy : G.Adj y c) :
    Robust G (insert c {z | z ∈ P.support}) := by
  let U : Set V := insert c {z | z ∈ P.support}
  have mem : ∀ w ∈ P.support, w ∈ U := fun _ hw => Or.inr hw
  intro T ht u hu hut v hv hvt
  by_cases hct : c ∈ T
  · have avoid : ∀ w ∈ P.support, w ∈ U \ (T : Set V) := by
      intro w hw
      refine ⟨mem _ hw, fun h => hc ?_⟩
      exact (Finset.card_le_one.mp ht w h c hct) ▸ hw
    have h₁ : u ∈ P.support := hu.resolve_left (fun h => hut (h.symm ▸ hct))
    have h₂ : v ∈ P.support := hv.resolve_left (fun h => hvt (h.symm ▸ hct))
    exact (support_to_end P avoid h₁).trans (support_to_end P avoid h₂).symm
  · have join (z : V) (hz : z ∈ U) (hzt : z ∉ T) : RIn G (U \ (T : Set V)) z c := by
      rcases hz with rfl | hz
      · exact RIn.rfl'
      have hcu : c ∈ U \ (T : Set V) := ⟨Or.inl rfl, hct⟩
      rcases support_after_cut P hp mem ht hz hzt with ⟨hn, hr⟩ | ⟨hn, hr⟩
      · exact hr.tail ⟨mem _ P.start_mem_support, hn⟩ hcu hx
      · exact hr.tail ⟨mem _ P.end_mem_support, hn⟩ hcu hy
    exact (join _ hu hut).trans (join _ hv hvt).symm

variable [Fintype V]

/-- The endpoint of a longest path has all its neighbours on that path. -/
theorem longest_in (G : SimpleGraph V) (hne : A.Nonempty) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ (∀ w ∈ P.support, w ∈ A) ∧
      ∀ z ∈ A, G.Adj u z → z ∈ P.support := by
  classical
  let good (n : ℕ) := ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧
    (∀ w ∈ P.support, w ∈ A) ∧ P.length = n
  obtain ⟨a, ha⟩ := hne
  have h₀ : good 0 := ⟨a, a, .nil, .nil, by simpa, rfl⟩
  obtain ⟨u, v, P, hp, haP, hl⟩ := Nat.findGreatest_spec (P := good)
    (Nat.zero_le (Fintype.card V)) h₀
  refine ⟨u, v, P, hp, haP, ?_⟩
  intro z hz hu
  by_contra hout
  have hbound := Finset.card_le_univ P.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hbound
  have better : good (P.length + 1) := by
    refine ⟨z, v, .cons hu.symm P, hp.cons hout, ?_, rfl⟩
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h => h.symm ▸ hz) (haP _)
  have := Nat.le_findGreatest hbound better
  omega

/-- A nonempty finite subgraph of minimum degree at least two contains
a robust vertex set of size at least three. -/
theorem exists_robust_of_two_neighbors (hne : A.Nonempty)
    (hdeg : ∀ z ∈ A, ∃ a b, a ∈ A ∧ b ∈ A ∧ G.Adj z a ∧ G.Adj z b ∧ a ≠ b) :
    ∃ B ⊆ A, 2 < B.ncard ∧ Robust G B := by
  obtain ⟨u, v, P, hp, ha, hn⟩ := longest_in G hne
  have hu := ha _ P.start_mem_support
  obtain ⟨a, b, haa, hba, hua, hub, hab⟩ := hdeg _ hu
  have hr : RIn G (A \ {u}) a b := by
    have h₁ := hn a haa hua
    have h₂ := hn b hba hub
    cases P with
    | nil => simp [hua.ne.symm] at h₁
    | cons h p =>
      have hh : ∀ w ∈ p.support, w ∈ A \ {u} := by
        intro w hw
        exact ⟨ha _ (by simp [hw]), fun he =>
          ((Walk.cons_isPath_iff h p).mp hp).2 ((show w = u from he) ▸ hw)⟩
      simp [hua.ne.symm] at h₁
      simp [hub.ne.symm] at h₂
      exact (support_to_end p hh h₁).trans (support_to_end p hh h₂).symm
  obtain ⟨Q, hq, -, hs⟩ := exists_induced_path (A := A \ {u}) (x := a)
    ⟨haa, hua.ne.symm⟩ hr
  have hq₀ : u ∉ Q.support := fun h => (hs u h).2 rfl
  refine ⟨insert u {w | w ∈ Q.support}, ?_, ?_, robust_close Q hq hq₀ hua.symm hub.symm⟩
  · rintro w (rfl | hw)
    · exact hu
    · exact (hs w hw).1
  · have hsize : 1 < {w | w ∈ Q.support}.ncard :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, Q.start_mem_support,
        Q.end_mem_support, hab⟩
    rw [Set.ncard_insert_of_notMem (by exact hq₀)]
    omega

end LovaszPathRemoval
