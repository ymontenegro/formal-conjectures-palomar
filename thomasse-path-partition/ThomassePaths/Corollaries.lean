/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import ThomassePaths.Bounds
public import ThomassePaths.Stability
import Mathlib.Tactic

/-!
# Theorem 1, Theorem 2 and known special cases

This file proves Theorems 1 and 2 of Thomassé's article. It also derives the theorems of Gallai and
Milgram, of Chen and Manalastas, and of Camion.
-/

@[expose] public section

open Relation

namespace Thomasse

/-- **Theorem 1** (Las Vergnas). See `Challenge.lean` for the statement in words. -/
theorem las_vergnas_forest_proof {V : Type*} [Fintype V] (D : Digraph V) (R : Finset V)
    (hdom : ∀ v, ∃ r ∈ R, ReflTransGen D.Adj r v)
    (hanti : ∀ r ∈ R, ∀ s ∈ R, ReflTransGen D.Adj r s → r = s) :
    ∃ p : V → V, (∀ v ∈ R, p v = v) ∧ (∀ v, v ∉ R → D.Adj (p v) v) ∧
      (∀ v, ∃ n : ℕ, p^[n] v ∈ R) ∧
      {v | ∀ w, w ∉ R → p w ≠ v}.ncard ≤ D.toSimpleGraphInclusive.indepNum := by
  classical
  have hu : ∀ {u v}, ReflTransGen D.Adj u v ↔ Rch D Finset.univ u v := by
    intro u v; simp [Thomasse.Rch]
  obtain ⟨p0, h0, F0, hr0⟩ := exists_forest D Finset.univ R (Finset.subset_univ _)
    fun v _ => (hdom v).imp fun r hr => ⟨hr.1, hu.1 hr.2⟩
  obtain ⟨p, h, F, hr, hl⟩ :=
    lasVergnas_reduce D _ (card_le_indepNum D) _ p0 h0 F0
  have hroots : ∀ v, p v = v ↔ v ∈ R := by
    intro s
    refine ⟨fun e => hr0 (hr (mem_roots.2 ⟨Finset.mem_univ _, e⟩)), fun hs => ?_⟩
    obtain ⟨r, hr', hrs⟩ := F.exists_root s (Finset.mem_univ _)
    exact hanti r (hr0 (hr hr')) s hs (hu.2 hrs) ▸ (mem_roots.1 hr').2
  refine ⟨p, fun v => (hroots v).2,
    fun v hv => (F.step v (Finset.mem_univ _) (mt (hroots v).1 hv)).1, fun v => ?_, ?_⟩
  · induction hn : h v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases hv : v ∈ R
      · exact ⟨0, hv⟩
      · obtain ⟨m, hm⟩ :=
          ih _ (hn ▸ (F.step v (Finset.mem_univ _) (mt (hroots v).1 hv)).2) (p v) rfl
        exact ⟨m + 1, hm⟩
  · refine le_trans ?_ hl
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
    refine Finset.mem_coe.2 (mem_leaves.2 ⟨Finset.mem_univ _, fun w _ e => ?_⟩)
    by_cases hw : w ∈ R
    · exact ((hroots w).2 hw).symm.trans e
    · exact absurd e (hv w hw)

/-- **Corollary 1.1** (Gallai and Milgram). The vertices of every finite digraph can be partitioned
into exactly `α` nonempty directed paths. -/
theorem gallai_milgram {V : Type*} [Fintype V] (D : Digraph V) :
    ∃ P : List (List V), P.length = D.toSimpleGraphInclusive.indepNum ∧
      (∀ l ∈ P, l ≠ [] ∧ l.IsChain D.Adj) ∧ P.flatten.Nodup ∧ ∀ v, v ∈ P.flatten := by
  classical
  obtain ⟨p, h, F, -, hl⟩ :=
    lasVergnas_reduce D _ (card_le_indepNum D) Finset.univ id (fun _ => 0)
      ⟨fun _ h => h, fun _ _ h => absurd rfl h⟩
  obtain ⟨L, H, hL⟩ := F.exists_paths
  obtain ⟨S, -, hS⟩ := exists_card_eq_indepNum D
  obtain ⟨P, HP, hP⟩ := H.refine ((length_le_of_last L _ H.ne H.nodup hL).trans hl)
    (hS ▸ Finset.card_le_card (Finset.subset_univ S))
  exact ⟨P, hP, fun l hl => ⟨HP.ne l hl, HP.chain l hl⟩, HP.nodup, fun v => by simp [HP.mem]⟩

/-- **Theorem 2** (Thomassé). See `Challenge.lean` for the statement in words. -/
theorem functional_digraph_proof {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v) :
    ∃ q : V → V, (∀ v, D.Adj (q v) v ∧ q v ≠ v) ∧ (∃ c, ∀ v, ∃ n : ℕ, q^[n] v = c) ∧
      {v | ∀ w, q w ≠ v}.ncard ≤ D.toSimpleGraphInclusive.indepNum - 1 := by
  classical
  -- deleting loops changes neither strong connectivity nor the stable sets
  let D' : Digraph V := ⟨fun u v => D.Adj u v ∧ u ≠ v⟩
  have hs : ∀ u v, ReflTransGen D'.Adj u v := by
    intro u v
    induction hstrong u v with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases e : b = c
      · exact e ▸ ih
      · exact ih.tail ⟨hbc, e⟩
  obtain ⟨q, h1, h2, h3⟩ := exists_functional hs _ fun S hS =>
    card_le_indepNum D S fun u hu v hv huv h => hS u hu v hv huv ⟨h, huv⟩
  refine ⟨q, h1, h2, ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  omega

/-- **Chen and Manalastas.** A strong digraph with `α ≤ 2` has a Hamiltonian path. -/
theorem chen_manalastas {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v)
    (h2 : D.toSimpleGraphInclusive.indepNum ≤ 2) :
    ∃ l : List V, l.IsChain D.Adj ∧ l.Nodup ∧ ∀ v, v ∈ l := by
  obtain ⟨P, h1, h3, h4, h5⟩ :=
    path_partition_of_card_le D hstrong 1 le_rfl
      (fun S hS => (card_le_indepNum D S hS).trans h2) 1 le_rfl Fintype.card_pos
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 h1
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h4 h5
  exact ⟨l, (h3 l (by simp)).2, h4, h5⟩

/-- **Camion**, the case `α = 1` of Theorem 2. A strong digraph on at least two vertices in which
any two vertices are joined by an arc has a Hamiltonian circuit, given as a cyclic permutation. -/
theorem camion {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v) (hT : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    ∃ s : Equiv.Perm V, (∀ v, D.Adj (s v) v) ∧ s.IsCycleOn Set.univ := by
  obtain ⟨q, h1, ⟨c, h2⟩, h3⟩ := functional_digraph_proof D hstrong
  have hα : D.toSimpleGraphInclusive.indepNum ≤ 1 := by
    obtain ⟨S, hS, hc⟩ := exists_card_eq_indepNum D
    rw [← hc, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact (hT a b hab).elim (hS a ha b hb hab) (hS b hb a ha (Ne.symm hab))
  have h0 : {v | ∀ w, q w ≠ v} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (by omega)
  have hsurj : Function.Surjective q := by
    intro v
    by_contra hcon
    push Not at hcon
    exact (Set.eq_empty_iff_forall_notMem.1 h0 v) hcon
  let s : Equiv.Perm V := Equiv.ofBijective q (Finite.surjective_iff_bijective.1 hsurj)
  have hs : ∀ v, Equiv.Perm.SameCycle s v c := by
    intro v
    obtain ⟨n, hn⟩ := h2 v
    refine ⟨n, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hn
  exact ⟨s, fun v => (h1 v).1, s.bijective.bijOn_univ, fun x _ y _ => (hs x).trans (hs y).symm⟩

end Thomasse
