/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Basic

/-!
# Lemmas on paths and disjoint families
-/

@[expose] public section

namespace SimpleGraph
namespace Mader
variable {V : Type*} {G : SimpleGraph V} {a b c : V}

/-- Cutting a path at a vertex. -/
theorem cut_path (p : G.Walk a b) (hp : p.IsPath) (hc : c ∈ p.support) :
    ∃ (q : G.Walk a c) (r : G.Walk c b), q.IsPath ∧ r.IsPath ∧ p = q.append r :=
  hp.mem_support_iff_exists_append.mp hc

/-- The first vertex of a walk in a set `S`: the initial part meets `S` only in its last vertex. -/
theorem first_hit (p : G.Walk a b) (S : Set V)
    (hit : ∃ v ∈ p.support, v ∈ S) :
    ∃ (w : V) (q : G.Walk a w) (r : G.Walk w b),
      p = q.append r ∧ w ∈ S ∧ ∀ v ∈ q.support, v ∈ S → v = w := by
  classical
  induction p with
  | nil =>
      obtain ⟨v, hv, hs⟩ := hit
      simp only [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨_, .nil, .nil, rfl, hs, by simp⟩
  | @cons a d b h p ih =>
      by_cases ha : a ∈ S
      · exact ⟨a, .nil, p.cons h, rfl, ha, by simp⟩
      · have hit' : ∃ v ∈ p.support, v ∈ S := by
          obtain ⟨v, hv, hs⟩ := hit
          simp only [Walk.support_cons, List.mem_cons] at hv
          exact ⟨v, hv.resolve_left (fun e => ha (e ▸ hs)), hs⟩
        obtain ⟨w, q, r, he, hw, hfirst⟩ := ih hit'
        refine ⟨w, q.cons h, r, ?_, hw, ?_⟩
        · simp [he]
        · intro v hv hs
          simp only [Walk.support_cons, List.mem_cons] at hv
          exact hfirst v (hv.resolve_left (fun e => ha (e ▸ hs))) hs

/-- Two paths that meet only in the common end concatenate to a path. -/
theorem append_path (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append,
    List.nodup_append']
  refine ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup, ?_⟩
  intro v hv hqv
  have hvp : v ∈ p.support := List.mem_of_mem_dropLast hv
  have e : v = b := meet v hvp hqv
  subst v
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat, List.nodup_append'] at hn
  exact hn.2.2 hv (by simp)

/-- A concatenation avoids every list that both parts avoid. -/
theorem append_disjoint (p : G.Walk a b) (q : G.Walk b c) (L : List V)
    (hp : p.support.Disjoint L) (hq : q.support.Disjoint L) :
    (p.append q).support.Disjoint L := by
  intro v hv hl
  rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact hp hv hl
  · exact hq hv hl

/-- A walk supported in a path is disjoint from what the path is disjoint from. -/
theorem disjoint_of_support_subset {d e : V} (p : G.Walk a b) (q : G.Walk c d)
    (r : G.Walk a e) (h : p.support.Disjoint q.support)
    (hr : r.support ⊆ p.support) : r.support.Disjoint q.support :=
  fun _ hv hw => h (hr hv) hw

/-- A walk that starts on a member of a disjoint family and uses only edges of the family stays on
that member. The condition on the first vertex also covers walks of length zero. -/
theorem anchored_in_packing {ι : Type*} {s : V → Option ι} {m : ℕ}
    (P : Fin m → G.SPath s) (hP : IsPacking P) (j : Fin m)
    (p : G.Walk a b) (ha : a ∈ (P j).walk.support)
    (he : ∀ e ∈ p.edges, e ∈ packingEdges P) :
    p.support ⊆ (P j).walk.support ∧ p.edges ⊆ (P j).walk.edges := by
  induction p with
  | nil => simpa using ha
  | @cons a d b h p ih =>
      have hedge : s(a, d) ∈ packingEdges P := he _ (by simp)
      obtain ⟨k, hk⟩ := hedge
      have hak := (P k).walk.fst_mem_support_of_mem_edges hk
      have hkj : k = j := by
        by_contra hne
        exact hP k j hne hak ha
      subst k
      have hd := (P j).walk.snd_mem_support_of_mem_edges hk
      have htail : ∀ e ∈ p.edges, e ∈ packingEdges P :=
        fun e hh => he e (by simp [hh])
      obtain ⟨hs, hes⟩ := ih hd htail
      constructor
      · simpa using List.cons_subset.mpr ⟨ha, hs⟩
      · simpa using List.cons_subset.mpr ⟨hk, hes⟩

/-- A path that uses only edges of another path with the same ends is equal to it. -/
theorem path_eq_of_edges_subset (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (he : q.edges ⊆ p.edges) : q = p := by
  induction p with
  | nil =>
      have hnil := Walk.isPath_iff_nil.mp hq
      cases hnil
      rfl
  | @cons a d b had p ih =>
      cases q with
      | nil =>
          have hnil := Walk.isPath_iff_nil.mp hp
          cases hnil
      | @cons _ e _ hae q =>
          have hed : e = d := by
            have hhead : s(a, e) ∈ (p.cons had).edges := he (by simp)
            have hx := hp.eq_snd_of_mem_edges hhead
            simpa using hx
          subst e
          have hp' := (Walk.cons_isPath_iff had p).mp hp
          have hq' := (Walk.cons_isPath_iff hae q).mp hq
          have het : q.edges ⊆ p.edges := by
            intro edge hedge
            have hx : edge ∈ (p.cons had).edges := he (by simp [hedge])
            simp only [Walk.edges_cons, List.mem_cons] at hx
            rcases hx with hx | hx
            · subst edge
              exact False.elim (hq'.2 (q.fst_mem_support_of_mem_edges hedge))
            · exact hx
          have eq := ih q hp'.1 hq'.1 het
          subst q
          rfl

end Mader
end SimpleGraph
