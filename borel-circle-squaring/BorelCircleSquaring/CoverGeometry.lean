/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic

/-!
# Geometry of the cover

The central step of Lemma A.5: a region is absorbed or separated by a whole collar.
-/

@[expose] public noncomputable section

open Set
namespace MarksUnger.CoverAux

variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

/-- `y` is the translate of `x` by a vector of norm at most `r`. -/
def NearP (r : ℕ) (x y : X) : Prop :=
  ∃ g : Fin d → ℤ, Near r g ∧ g +ᵥ x = y

lemma nearP_refl (r : ℕ) (x : X) : NearP (d := d) r x x :=
  ⟨0, fun _ => by simp, zero_vadd _ _⟩

lemma nearP_symm {r : ℕ} {x y : X} (h : NearP (d := d) r x y) : NearP (d := d) r y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨-g, near_neg hg, by simp⟩

lemma nearP_mono {r s : ℕ} (hrs : r ≤ s) {x y : X} (h : NearP (d := d) r x y) :
    NearP (d := d) s x y := by
  obtain ⟨g, hg, hxy⟩ := h
  exact ⟨g, fun j => (hg j).trans (by exact_mod_cast hrs), hxy⟩

lemma nearP_trans {r s : ℕ} {x y z : X} (h : NearP (d := d) r x y)
    (h' : NearP (d := d) s y z) : NearP (d := d) (r+s) x z := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨h, hh, rfl⟩ := h'
  refine ⟨h+g, fun j => ?_, by simp [vadd_vadd]⟩
  change |h j + g j| ≤ (r+s : ℕ)
  calc
    |h j + g j| ≤ |h j| + |g j| := abs_add_le _ _
    _ ≤ (s : ℤ) + r := add_le_add (hh j) (hg j)
    _ = ((r+s : ℕ) : ℤ) := by push_cast; omega

/-- The `r`-neighbourhood of `S`. -/
def Ball (r : ℕ) (S : Set X) : Set X := {y | ∃ x ∈ S, NearP (d := d) r x y}

/-- Some point of `S` is within `r` of some point of `T`. -/
def Close (r : ℕ) (S T : Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, NearP (d := d) r x y

/-- No point of `S` is within `r` of a point of `T`. -/
def Far (r : ℕ) (S T : Set X) : Prop := ¬ Close (d := d) r S T

/-- Any two points of `S` are within `r` of each other. -/
def DiamLE (r : ℕ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, NearP (d := d) r x y

/-- Add to `S` the `r`-neighbourhood of every set of `Z` that is `r`-close to `S`. -/
def Absorb (r : ℕ) (S : Set X) (Z : Set (Set X)) : Set X :=
  S ∪ {y | ∃ R ∈ Z, Close (d := d) r S R ∧ y ∈ Ball (d := d) r R}

lemma close_symm {r : ℕ} {S T : Set X} (h : Close (d := d) r S T) :
    Close (d := d) r T S := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨y,hy,x,hx,nearP_symm h⟩

lemma subset_ball (r : ℕ) (S : Set X) : S ⊆ Ball (d := d) r S :=
  fun x hx => ⟨x,hx,nearP_refl r x⟩

lemma ball_mono {r : ℕ} {S T : Set X} (h : S ⊆ T) :
    Ball (d := d) r S ⊆ Ball (d := d) r T := by
  rintro y ⟨x,hx,hxy⟩
  exact ⟨x,h hx,hxy⟩

lemma ball_ball {r s : ℕ} (S : Set X) :
    Ball (d := d) r (Ball (d := d) s S) ⊆ Ball (d := d) (s+r) S := by
  rintro z ⟨y,⟨x,hx,hxy⟩,hyz⟩
  exact ⟨x,hx,nearP_trans hxy hyz⟩

lemma ball_finite {r : ℕ} {S : Set X} (hS : S.Finite) : (Ball (d := d) r S).Finite := by
  have h : Ball (d := d) r S ⊆ (fun p : (Fin d → ℤ) × X => p.1 +ᵥ p.2) ''
      ({g | Near r g} ×ˢ S) := by
    rintro y ⟨x,hx,g,hg,rfl⟩
    exact ⟨(g,x),⟨hg,hx⟩,rfl⟩
  exact (((near_finite r).prod hS).image _).subset h

lemma subset_absorb (r : ℕ) (S : Set X) (Z : Set (Set X)) :
    S ⊆ Absorb (d := d) r S Z := subset_union_left

theorem absorb_bound {r : ℕ} {S : Set X} {Z : Set (Set X)}
    (hdiam : ∀ R ∈ Z, DiamLE (d := d) r R) :
    Absorb (d := d) r S Z ⊆ Ball (d := d) (3*r) S := by
  rintro y (hy | ⟨R,hR,⟨a,ha,b,hb,hab⟩,c,hc,hcy⟩)
  · exact subset_ball _ _ hy
  · refine ⟨a,ha,?_⟩
    convert nearP_trans (nearP_trans hab (hdiam R hR b hb c hc)) hcy using 1; omega

/-- If a region was not selected, the other collars stay away from it as well. -/
theorem absorb_dichotomy {r : ℕ} {S R : Set X} {Z : Set (Set X)} (hR : R ∈ Z)
    (hsep : ∀ U ∈ Z, ∀ V ∈ Z, U ≠ V → Far (d := d) (2*r) U V) :
    Ball (d := d) r R ⊆ Absorb (d := d) r S Z ∨
      Far (d := d) r R (Absorb (d := d) r S Z) := by
  by_cases h : Close (d := d) r S R
  · exact Or.inl fun y hy => Or.inr ⟨R,hR,h,hy⟩
  · right
    rintro ⟨x,hx,y,hy,hxy⟩
    rcases hy with hy | ⟨T,hT,hST,z,hz,hzy⟩
    · exact h ⟨y,hy,x,hx,nearP_symm hxy⟩
    · have hne : R ≠ T := fun he => h (he ▸ hST)
      apply hsep R hR T hT hne
      refine ⟨x,hx,z,hz,?_⟩
      convert nearP_trans hxy (nearP_symm hzy) using 1; omega

/-- Separation decreases by at most the radii of the two thickenings. -/
theorem far_balls {r s t : ℕ} {S T : Set X}
    (h : Far (d := d) (r+t+s) S T) :
    Far (d := d) t (Ball (d := d) r S) (Ball (d := d) s T) := by
  rintro ⟨x,⟨a,ha,hax⟩,y,⟨b,hb,hby⟩,hxy⟩
  exact h ⟨a,ha,b,hb,nearP_trans (nearP_trans hax hxy) (nearP_symm hby)⟩

theorem absorb_finite {r : ℕ} {S : Set X} {Z : Set (Set X)} (hS : S.Finite)
    (hdiam : ∀ R ∈ Z, DiamLE (d := d) r R) : (Absorb (d := d) r S Z).Finite :=
  (ball_finite hS).subset (absorb_bound hdiam)

/-- The dichotomy persists after enlarging the region by a smaller radius. -/
theorem dichotomy_persists {r s t : ℕ} {R Q Q' : Set X} (ht : t+s ≤ r)
    (hQ : Q ⊆ Q') (hQ' : Q' ⊆ Ball (d := d) s Q)
    (h : Ball (d := d) r R ⊆ Q ∨ Far (d := d) r R Q) :
    Ball (d := d) r R ⊆ Q' ∨ Far (d := d) t R Q' := by
  rcases h with h | h
  · exact Or.inl (h.trans hQ)
  · right
    rintro ⟨x,hx,y,hy,hxy⟩
    obtain ⟨z,hz,hzy⟩ := hQ' hy
    exact h ⟨x,hx,z,hz,nearP_mono ht (nearP_trans hxy (nearP_symm hzy))⟩

end MarksUnger.CoverAux
