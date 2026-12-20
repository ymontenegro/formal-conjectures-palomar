/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Improve
public import EdgeRanks.Requests

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {F : Set V} {k : ℕ}
variable {E A T : Finset V} {Y : Finset (V × V)} {x y : V}

noncomputable def protectedSet (A : Finset V) (Y : Finset (V × V)) : Finset V :=
  A ∪ (Y.image Prod.fst ∪ Y.image Prod.snd)

theorem protected_bounds (ha : A.card ≤ T.card) (hy : Y.card ≤ k * T.card)
    (haf : (A : Set V) ⊆ F) (hyf : ∀ p ∈ Y, p.1 ∈ F ∧ p.2 ∈ F) :
    (protectedSet A Y).card ≤ T.card + 2 * (k * T.card) ∧
      (protectedSet A Y : Set V) ⊆ F := by
  constructor
  · have h1 := Finset.card_union_le A (Y.image Prod.fst ∪ Y.image Prod.snd)
    have h2 := Finset.card_union_le (Y.image Prod.fst) (Y.image Prod.snd)
    have h3 : (Y.image Prod.fst).card ≤ Y.card := Finset.card_image_le
    have h4 : (Y.image Prod.snd).card ≤ Y.card := Finset.card_image_le
    unfold protectedSet
    omega
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact haf h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hyf p hp).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hyf p hp).2

/-- The new center avoids both extreme visits and the middle contact.
The number of reservations is independent of the number of requested links. -/
theorem fresh_center [Finite V] (ht : T.card < k)
    (hf : 4 * (width k) ^ 2 < F.ncard)
    (he : E.card ≤ T.card + 2 * (k * T.card)) (a b c : V) :
    ∃ v ∈ F, v ∉ E ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  let Z := insert a (insert b (insert c E))
  have hz : Z.card < F.ncard := by
    have h1 := Finset.card_insert_le a (insert b (insert c E))
    have h2 := Finset.card_insert_le b (insert c E)
    have h3 := Finset.card_insert_le c E
    have h4 := (room_contact ht (le_refl (width k))).1
    have h5 := square_le (room_core (k := k) (by omega)).1
    have h6 := (room_core (k := k) (by omega)).1
    unfold Z
    omega
  obtain ⟨v, hv, hn⟩ := survives hz
  simp only [Z, Finset.mem_insert, not_or] at hn
  exact ⟨v,hv,hn.2.2.2,hn.1,hn.2.1,hn.2.2.1⟩

noncomputable def jobs (A : Finset V) (Y : Finset (V × V)) (v b : V) : Finset (V × V) :=
  insert (v,b) ((A ×ˢ A) ∪ Y ∪ A.image (fun z => (v,z)))

theorem job_count (ht : T.card < k) (ha : A.card ≤ T.card) (hy : Y.card ≤ k * T.card)
    (v b : V) :
    16 * ((jobs A Y v b).card + 1) + ((insert v (insert b (protectedSet A Y))).card + 2)
      ≤ width k := by
  have hj : (jobs A Y v b).card + 1 ≤ T.card ^ 2 + k * T.card + T.card + 2 := by
    let L := A.image (fun z => (v,z))
    have h1 := Finset.card_insert_le (v,b) ((A ×ˢ A) ∪ Y ∪ L)
    have h2 := Finset.card_union_le ((A ×ˢ A) ∪ Y) L
    have h3 := Finset.card_union_le (A ×ˢ A) Y
    have h4 : L.card ≤ A.card := Finset.card_image_le
    have h5 : (A ×ˢ A).card ≤ T.card ^ 2 := by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul ha ha
    change (insert (v,b) ((A ×ˢ A) ∪ Y ∪ L)).card + 1 ≤ _
    omega
  let U := insert v (insert b (protectedSet A Y))
  have hu : U.card + 2 ≤ T.card + 2 * (k * T.card) + 4 := by
    have h1 := Finset.card_insert_le v (insert b (protectedSet A Y))
    have h2 := Finset.card_insert_le b (protectedSet A Y)
    have h3 := (protected_bounds (F := Set.univ) ha hy (Set.subset_univ _)
      (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩)).1
    unfold U
    omega
  simpa only [Finset.card_range] using room_reserved (T := Finset.range (U.card+2)) ht hj
    (by simpa only [Finset.card_range] using hu)

theorem job_ends (v b : V) :
    ∀ p ∈ jobs A Y v b, p.1 ∈ insert v (insert b (protectedSet A Y)) ∧
      p.2 ∈ insert v (insert b (protectedSet A Y)) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp
  have ha (z) (h : z ∈ A) : z ∈ insert v (insert b (protectedSet A Y)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl h)))
  rcases Finset.mem_union.mp hp with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact ⟨ha _ (Finset.mem_product.mp h).1, ha _ (Finset.mem_product.mp h).2⟩
    · have h1 : p.1 ∈ Y.image Prod.fst := Finset.mem_image.mpr ⟨p,h,rfl⟩
      have h2 : p.2 ∈ Y.image Prod.snd := Finset.mem_image.mpr ⟨p,h,rfl⟩
      simp [protectedSet,h1,h2]
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_insert_self _ _,ha _ hz⟩

theorem job_pairs {a b : V} (ha : a ∈ A) (hb : b ∈ A) (v c : V) : (a,b) ∈ jobs A Y v c :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inl (Finset.mem_product.mpr ⟨ha,hb⟩)))))

theorem job_star {a : V} (ha : a ∈ A) (v c : V) : (v,a) ∈ jobs A Y v c :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))

theorem job_fans (v c : V) : Y ⊆ jobs A Y v c :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h))))

theorem unit_room : 16 * (0 ^ 2 + 1 * 0 + 0 + 2) + (0 + 2 * (1 * 0) + 4) = width 1 := rfl

end LovaszPathRemoval.Edge
