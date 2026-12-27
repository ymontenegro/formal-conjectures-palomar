/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverRecursion

/-!
# Separation of boundaries

Both sides of the boundaries are separated, with integer constants.
-/

@[expose] public noncomputable section

open Set
namespace MarksUnger.CoverAux
variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

/-- The points of `X` with a neighbour on the other side of `S`. -/
def NearBoundary (S : Set X) : Set X :=
  {x | ∃ y, NearP (d := d) 1 x y ∧ ¬(x ∈ S ↔ y ∈ S)}

lemma nearBoundary_balls {S : Set X} {x : X} (hx : x ∈ NearBoundary (d := d) S) :
    x ∈ Ball (d := d) 1 S ∧ x ∈ Ball (d := d) 1 Sᶜ := by
  obtain ⟨y,hxy,h⟩ := hx
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun hy => h ⟨fun _ => hy, fun _ => hx⟩
    exact ⟨⟨x,hx,nearP_refl _ _⟩,⟨y,hy,nearP_symm hxy⟩⟩
  · have hy : y ∈ S := by by_contra hy; exact h ⟨fun h => (hx h).elim,fun h => (hy h).elim⟩
    exact ⟨⟨y,hy,nearP_symm hxy⟩,⟨x,hx,nearP_refl _ _⟩⟩

theorem nearBoundary_far {n r : ℕ} (hr : n+2 ≤ r) {S T : Set X}
    (h : Far (d := d) r S T) {x y : X} (hx : x ∈ NearBoundary (d := d) S)
    (hy : y ∈ NearBoundary (d := d) T) : ¬ NearP (d := d) n x y := by
  intro hxy
  obtain ⟨a,ha,hax⟩ := (nearBoundary_balls hx).1
  obtain ⟨b,hb,hby⟩ := (nearBoundary_balls hy).1
  exact h ⟨a,ha,b,hb,nearP_mono (by omega)
    (nearP_trans (nearP_trans hax hxy) (nearP_symm hby))⟩

theorem nearBoundary_collar {n r : ℕ} (hr : n+2 ≤ r) {S T : Set X}
    (h : Ball (d := d) r S ⊆ T) {x y : X} (hx : x ∈ NearBoundary (d := d) S)
    (hy : y ∈ NearBoundary (d := d) T) : ¬ NearP (d := d) n x y := by
  intro hxy
  obtain ⟨a,ha,hax⟩ := (nearBoundary_balls hx).1
  obtain ⟨b,hb,hby⟩ := (nearBoundary_balls hy).2
  exact hb (h ⟨a,ha,nearP_mono (by omega)
    (nearP_trans (nearP_trans hax hxy) (nearP_symm hby))⟩)

theorem region_boundaries (n : ℕ) (C : ℕ → Set X)
    (hC : ∀ i, Discrete d (4*scale n i) (C i)) {i j : ℕ} {x y v w : X}
    (hx : x ∈ C i) (hy : y ∈ C j)
    (hv : v ∈ NearBoundary (d := d) (region (d := d) n C i x))
    (hw : w ∈ NearBoundary (d := d) (region (d := d) n C j y))
    (hvw : NearP (d := d) n v w) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases region_dichotomy n C hC hij hx y with h | h
    · exact (nearBoundary_collar (by have := scale_ge n i; omega) h hv hw hvw).elim
    · exact (nearBoundary_far (by omega) h hv hw hvw).elim
  · subst j
    refine ⟨rfl,?_⟩
    by_contra hxy
    exact nearBoundary_far (by have := scale_ge n i; omega)
      (region_separation_same_level n C hC i hx hy hxy) hv hw hvw
  · rcases region_dichotomy n C hC hij hy x with h | h
    · exact (nearBoundary_collar (by have := scale_ge n j; omega) h hw hv (nearP_symm hvw)).elim
    · exact (nearBoundary_far (by omega) h hw hv (nearP_symm hvw)).elim

lemma boundary_pattern {S : Set X} {x : X} {P : Finset (Fin d → ℤ)}
    (hP : ∀ g, g ∈ P ↔ g +ᵥ x ∈ S) {v : Fin d → ℤ} (hv : v ∈ BoundaryVertices P) :
    v +ᵥ x ∈ NearBoundary (d := d) S := by
  obtain ⟨p,hp,hv⟩ := hv
  refine ⟨(v+p) +ᵥ x,⟨p,hp,by rw [vadd_vadd,add_comm]⟩,?_⟩
  simpa only [← hP] using hv

end MarksUnger.CoverAux
