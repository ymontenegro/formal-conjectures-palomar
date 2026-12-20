/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Network

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {F S C U D : Set V} {T : Finset V}
variable {L : V → Set V} {f : V → V} {R : Finset (V × V)} {M : V → V → Set V}
variable {v x y : V} {P Q : G.Walk x y}

theorem Threads.keep (h : Threads (G.deleteEdges P.edgeSet) Dᶜ (T : Set V) S)
    {J : Set V} (hd : Detour P Q C J) (hc : C ⊆ D) :
    Threads (G.deleteEdges Q.edgeSet) Dᶜ (T : Set V) S := by
  obtain ⟨A, hd', ha⟩ := h
  refine ⟨A, hd', fun i => ?_⟩
  obtain ⟨hs, s, h, hj⟩ := ha i
  exact ⟨hs, s, h, hj.keep hd (fun _ h h' => hs h (hc h'))⟩

/-- Each arm runs from v to a tip in F, back to a cut vertex or the extra
start, then to S. Only the parts outside v have to be pairwise disjoint. -/
theorem Network.gain (n : Network H F C U R M)
    (h : Access H D F T f L) (hf : F ⊆ D) (ht : ∀ i ∈ T, f i ∈ U)
    (hne : ∀ i ∈ T, f i ≠ v) (hr : ∀ i ∈ T, (v, f i) ∈ R)
    (ho : Threads H Dᶜ (T : Set V) S) :
    HasRank H S v T.card := by
  obtain ⟨A, ha, ha'⟩ := ho
  let I := ↥(T : Set V)
  let B (i : I) := L i ∪ A i
  have huo (i : I) := (ha' i).1
  have hors (i : I) : (i.val : V) ∈ A i := by
    obtain ⟨_, _, _, h⟩ := ha' i
    exact h.1
  have cross (i j : I) (hij : i ≠ j) : Disjoint (L i) (A j) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he : z = i.val := (h.loc _ i.property hz).resolve_right (huo j hz')
    subst z
    exact Set.disjoint_left.mp (ha _ _ hij) (hors i) hz'
  have hb : Separated B := by
    intro i j hij
    unfold B
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨h.sep _ i.property _ j.property (fun e => hij (Subtype.ext e)), cross i j hij⟩,
      ⟨(cross j i hij.symm).symm, ha i j hij⟩⟩
  have hbtip (i : I) (z) (hz : z ∈ B i) (hzf : z ∈ F) : z = f i := by
    exact hz.elim (fun hl => h.ends _ i.property z hl hzf)
      (fun ha => (huo i ha (hf hzf)).elim)
  let W (i : I) := M v (f i) ∪ B i
  have clash (i j : I) (hij : i ≠ j) {z : V} (hz : z ∈ B i)
      (hm : z ∈ M v (f j)) : False := by
    have he := hbtip i z hz (n.loc _ _ (hr _ j.property) hm)
    subst z
    exact (n.reserve _ _ (hr _ j.property) _ hm (ht _ i.property)).elim (hne _ i.property)
      (h.inj i.property j.property (fun e => hij (Subtype.ext e)))
  have hdis : Separated fun i => W i \ {v} := by
    intro i j hij
    have he := h.inj i.property j.property (fun e => hij (Subtype.ext e))
    apply Set.disjoint_left.mpr
    rintro z ⟨hz, hnv⟩ ⟨hz', _⟩
    rcases hz with hi|hi <;> rcases hz' with hj|hj
    · have hp := hr _ i.property
      have hq := hr _ j.property
      have hu := n.meet _ _ _ _ hp hq (fun e => he (congrArg Prod.snd e)) _ hi hj
      exact he (((n.reserve _ _ hp z hi hu).resolve_left hnv).symm.trans
        ((n.reserve _ _ hq z hj hu).resolve_left hnv))
    · exact clash j i hij.symm hj hi
    · exact clash i j hij hi hj
    · exact Set.disjoint_left.mp (hb i j hij) hi hj
  intro Z hz hvz
  have hz' : Z.card < Fintype.card I := by simp [I, hz]
  obtain ⟨i, hi⟩ := hdis.survives hz'
  have hsub : W i ⊆ (Z : Set V)ᶜ := by
    intro z hw
    by_cases he : z = v
    · exact he.symm ▸ hvz
    · exact Set.disjoint_left.mp hi ⟨hw, he⟩
  obtain ⟨_, s, hs, hj⟩ := ha' i
  have hw := (n.join _ _ (hr _ i.property)).merge ((h.join _ i.property).flip.merge hj)
  exact ⟨s, hs, hsub hw.2.1, hw.2.2.mono hsub⟩

end LovaszPathRemoval.Edge
