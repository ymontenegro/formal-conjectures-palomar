/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Linkage
public import ThomasWollan.Main

/-! # Applying the Thomas–Wollan theorem to repeated terminals

The imported bound is Juan Pablo Traverso Gianini's proof of
[ThomasWollan.isKLinked_of_connected](https://github.com/jtraverso/thomas-wollan-linkage/blob/30e3c67717427618e541b2e698dddf6d37aec2ab/ThomasWollan/Main.lean).
It requires connectivity 16r for distinct terminals.
-/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r k : ℕ}

theorem tw_connectivity (G : SimpleGraph V) (q : ℕ) :
    G.IsKConnected q ↔ Hamiltonicity.IsKConnected G q := by
  classical
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨hc, fun S hs => ?_⟩
    rw [Set.ncard_eq_toFinset_card'] at hs
    have h := hd S.toFinset hs
    rw [Set.coe_toFinset] at h
    exact h
  · rintro ⟨hc, hd⟩
    exact ⟨hc, fun S hs => hd S (by simpa using hs)⟩

theorem distinct_routes (hg : G.IsKConnected (16 * r)) : DistinctLink G r := by
  classical
  exact (ThomasWollan.isKLinked_of_connected r G ((tw_connectivity G _).mp hg)).2

theorem routes (hg : G.IsKConnected k) (hr : 18 * r ≤ k) (s t : Fin r → V) :
    Routes G s t :=
  repeated_of_distinct (fun h => distinct_routes h) (smaller hg hr) s t

theorem reserved_routes (hg : G.IsKConnected k) (s t : Fin r → V) (T : Finset V)
    (hst : ∀ i, s i ∈ T ∧ t i ∈ T) (hr : 16 * r + T.card ≤ k) :
    ReservedRoutes G s t T :=
  reserved_of_distinct (fun h => distinct_routes h) hg s t T hst hr

end LovaszPathRemoval.Edge
