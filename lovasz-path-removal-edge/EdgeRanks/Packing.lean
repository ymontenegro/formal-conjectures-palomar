/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Bundles
public import MengerHamilton.Menger

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {A S D W F : Set V} {T : Finset V}
variable {n k : ℕ} {v : V}

/-- Apply the set version of Menger inside W. Common endpoints and n = 0
are allowed. The result records the vertex sets of the disjoint paths. -/
theorem Supply.pack (h : Supply H W A S n) : Bundle H W A S n := by
  let L := {u : W | u.val ∈ A}.toFinset
  let R := {u : W | u.val ∈ S}.toFinset
  obtain ⟨Z, sep, a, b, p, hp, hd⟩ := Menger.exists_separator_and_paths (H.induce W) L R
  have hz : n ≤ Z.card := by
    by_contra! hlt
    let Y := Z.image Subtype.val
    have hy : Y.card < n := Finset.card_image_le.trans_lt hlt
    obtain ⟨x, hx, y, hy, hxl, hyr, hr⟩ := h Y hy
    have hsub := hr.induce Z (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩) hxl.1 hyr.1
    have hx' : (⟨x,hxl.1⟩ : W) ∈ (Z : Set W)ᶜ :=
      fun hz => hxl.2 (Finset.mem_image.mpr ⟨_, hz, rfl⟩)
    obtain ⟨q, hq⟩ := exists_walk_of_rIn hx' hsub
    obtain ⟨z, hz, hmem⟩ := sep _ (Set.mem_toFinset.mpr hx) _ (Set.mem_toFinset.mpr hy) q
    exact hq z hmem hz
  let e := Fin.castLE hz
  refine ⟨fun i => Subtype.val '' {z | z ∈ (p (e i)).support}, ?_, fun i => ⟨?_,
    (a (e i)).val, (Set.mem_toFinset.mp (hp (e i)).1 : a (e i) ∈ {u : W | u.val ∈ A}), (b (e i)).val,
    (Set.mem_toFinset.mp (hp (e i)).2.1 : b (e i) ∈ {u : W | u.val ∈ S}), induced_join (p _)⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have heq : y = x := Subtype.ext he
    exact hd _ _ (fun eq => hij (Fin.ext (congrArg (fun x : Fin Z.card => x.val) eq))) x hx (heq ▸ hy)
  · rintro _ ⟨u, _, rfl⟩
    exact u.property

theorem Side.to_inside (h : Side H S T D) (hr : ∀ x, T.card ≤ rank H S k x)
    (hf : F ⊆ D) (hn : T.card ≤ F.ncard) :
    Threads H (D ∪ (T : Set V)) (T : Set V) F :=
  (h.inner hr hf hn).pack.threads (Set.ncard_coe_finset _)

theorem MaxSide.to_core (h : MaxSide H S T D) (hv : v ∉ D) (ht : v ∉ T) :
    Threads H Dᶜ (insert v (T : Set V)) S :=
  (h.outer hv ht).pack.threads (by rw [Set.ncard_insert_of_notMem ht, Set.ncard_coe_finset])

theorem fan_iff (hv : v ∉ S) :
    HasRank H S v n ↔ Bundle H {v}ᶜ (H.neighborSet v) S n :=
  ⟨fun h => (fan_supply h hv).pack, fun h => h.hasRank⟩

end LovaszPathRemoval.Edge
