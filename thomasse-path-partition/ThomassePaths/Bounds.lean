/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.Functional
public import ThomassePaths.Paths
import Mathlib.Tactic

/-!
# The two theorems for any bound on the size of stable sets

Here stable sets have at most `k + 1` elements, with `k ≥ 1`. The final statements take `k = α - 1`.
-/

@[expose] public section

open Relation

namespace Thomasse

/-- A strong digraph whose stable sets have at most `k + 1` elements, with `k ≥ 1`, has a spanning
arborescence with at most `k` leaves. The root is `r` and `p v` is the parent of `v`. -/
theorem arborescence_of_card_le {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hstrong : ∀ u v, Relation.ReflTransGen D.Adj u v) (k : ℕ) (hk : 1 ≤ k)
    (hstable : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k + 1) :
    ∃ (r : V) (p : V → V), p r = r ∧ (∀ v, v ≠ r → D.Adj (p v) v) ∧
      (∀ v, ∃ n : ℕ, p^[n] v = r) ∧
      {v | ∀ w, w ≠ r → p w ≠ v}.ncard ≤ k := by
  classical
  rcases subsingleton_or_nontrivial V with hs | hn
  · obtain ⟨r⟩ := ‹Nonempty V›
    exact ⟨r, id, rfl, fun v hv => absurd (Subsingleton.elim v r) hv,
      fun v => ⟨0, Subsingleton.elim _ _⟩, (Set.ncard_le_one_of_subsingleton _).trans hk⟩
  · obtain ⟨q, h1, h2, h3⟩ := exists_functional hstrong _ hstable
    obtain ⟨r, p, h4, h5, h6, h7⟩ :=
      arborescence_of_functional q h1 h2 k hk (by omega)
    refine ⟨r, p, h4, h5, h6, ?_⟩
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    exact h7

/-- A partition into at most `k` paths. -/
theorem exists_pathPartition {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hstrong : ∀ u v, ReflTransGen D.Adj u v) (k : ℕ) (hk : 1 ≤ k)
    (hstable : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k + 1) :
    ∃ L, IsPathPartition D Finset.univ L ∧ L.length ≤ k := by
  classical
  obtain ⟨r, p, h1, h2, h3, h4⟩ := arborescence_of_card_le D hstrong k hk hstable
  -- the rank is the distance to the root
  have F : IsForest D Finset.univ p (fun v => Nat.find (h3 v)) := by
    refine ⟨fun _ _ => Finset.mem_univ _, fun v _ hv => ?_⟩
    have hvr : v ≠ r := fun e => hv (e ▸ h1)
    refine ⟨h2 v hvr, ?_⟩
    have hs := Nat.find_spec (h3 v)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find (h3 v))
      (fun e => hvr (by rw [e] at hs; exact hs))
    rw [hm, Function.iterate_succ_apply] at hs
    exact (Nat.find_min' (h3 (p v)) hs).trans_lt (by omega)
  obtain ⟨L, H, hL⟩ := F.exists_paths
  refine ⟨L, H, (length_le_of_last L _ H.ne H.nodup hL).trans (le_trans ?_ h4)⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro w hw e
  obtain rfl := (mem_leaves.1 hv).2 w (Finset.mem_univ _) e
  -- a fixed point other than `r` does not reach `r`
  obtain ⟨n, hn⟩ := h3 w
  exact hw ((Function.iterate_fixed e n).symm.trans hn)

/-- A partition into exactly `m` nonempty directed paths, for every `m` from `k` to `|V|`. -/
theorem path_partition_of_card_le {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hstrong : ∀ u v, Relation.ReflTransGen D.Adj u v) (k : ℕ) (hk : 1 ≤ k)
    (hstable : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k + 1)
    (m : ℕ) (hkm : k ≤ m) (hm : m ≤ Fintype.card V) :
    ∃ P : List (List V), P.length = m ∧ (∀ l ∈ P, l ≠ [] ∧ l.IsChain D.Adj) ∧
      P.flatten.Nodup ∧ ∀ v, v ∈ P.flatten := by
  classical
  obtain ⟨L, H, hL⟩ := exists_pathPartition D hstrong k hk hstable
  obtain ⟨L', H', hL'⟩ := H.refine (hL.trans hkm) hm
  exact ⟨L', hL', fun l hl => ⟨H'.ne l hl, H'.chain l hl⟩, H'.nodup, fun v => by simp [H'.mem]⟩

end Thomasse
