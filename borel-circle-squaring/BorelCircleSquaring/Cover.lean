/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverBoundary
public import BorelCircleSquaring.CoverMeasurability
public import BorelCircleSquaring.CoverConnected

/-!
# The Borel cover

Theorem 5.5: a Borel cover by finite regions whose boundaries are separated, reaching every point.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
namespace MarksUnger
namespace CoverAux
variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

lemma orbit_injective (hl : IsFree d X) (x : X) :
    Function.Injective (fun g : Fin d → ℤ => g +ᵥ x) := by
  intro g h he
  change g +ᵥ x = h +ᵥ x at he
  have hz : (g-h) +ᵥ x = x := by
    rw [sub_eq_neg_add, ← vadd_vadd, he]
    simp
  exact sub_eq_zero.mp (hl _ _ hz)

lemma region_subset_orbit (n : ℕ) (C : ℕ → Set X) (i : ℕ) (c : X) :
    ∀ y ∈ region (d := d) n C i c, ∃ g : Fin d → ℤ, g +ᵥ c = y := by
  intro y hy
  obtain ⟨z,hz,g,hg,hgy⟩ := (region_diam_bound n C i).1 c hy
  have hz : z = c := hz
  subst z
  exact ⟨g,hgy⟩

lemma pattern_finite (hl : IsFree d X) (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    {g : Fin d → ℤ | g +ᵥ x ∈ region (d := d) n C i x}.Finite := by
  refine (near_finite (reach n i)).subset ?_
  intro g hg
  obtain ⟨z,hz,h,hh,he⟩ := (region_diam_bound n C i).1 x hg
  have hz : z = x := hz
  subst z
  exact (orbit_injective hl x he) ▸ hh

/-- The displacements from `x` to the points of its region, as a finite set. -/
def pattern (hl : IsFree d X) (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) : Finset (Fin d → ℤ) :=
  (pattern_finite hl n C i x).toFinset

@[simp] lemma mem_pattern (hl : IsFree d X) (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X)
    (g : Fin d → ℤ) : g ∈ pattern hl n C i x ↔ g +ᵥ x ∈ region (d := d) n C i x :=
  Set.Finite.mem_toFinset _

lemma coe_pattern (hl : IsFree d X) (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    (pattern hl n C i x : Set (Fin d → ℤ)) = {g | g +ᵥ x ∈ region (d := d) n C i x} := by
  ext g
  exact mem_pattern hl n C i x g

section Measurability
variable [MeasurableSpace X]

theorem absorptions_fibMeasurable (hact : MeasurableAction d X) {r : ℕ → ℕ} {C : ℕ → Set X}
    {R : ℕ → X → Set X} {m : ℕ} (hC : ∀ k < m, MeasurableSet (C k))
    (hR : ∀ k < m, FibMeasurable d (R k))
    (ho : ∀ k < m, ∀ c, ∀ y ∈ R k c, ∃ g : Fin d → ℤ, g +ᵥ c = y)
    {S : X → Set X} (hS : FibMeasurable d S) :
    FibMeasurable d fun x => Absorptions (d := d) r (fun k => {Q | ∃ c ∈ C k, Q = R k c}) m (S x) :=
        by
  induction m generalizing S with
  | zero => exact hS
  | succ m ih =>
    exact ih (fun k hk => hC k (by omega)) (fun k hk => hR k (by omega))
      (fun k hk => ho k (by omega))
      (fibMeasurable_absorb hact _ (hC m (by omega)) hS (hR m (by omega)) (ho m (by omega)))

theorem region_fibMeasurable (hact : MeasurableAction d X) (hl : IsFree d X) (n : ℕ)
    (C : ℕ → Set X) (hC : ∀ i, MeasurableSet (C i)) (i : ℕ) :
    FibMeasurable d (region (d := d) n C i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h := absorptions_fibMeasurable hact (r := scale n) (C := C) (R := region (d := d) n C)
      (m := i) (fun k _ => hC k) ih (fun k _ => region_subset_orbit n C k)
      (fibMeasurable_ball hl (scale n i / 4))
    intro g
    convert h g using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [region_eq]
    rfl

end Measurability
end CoverAux

open CoverAux

/-- **Theorem 5.5**, in the form needed for Borel rounding. The cover reaches every point, and the
scale `n` separates the vertices on both sides of the boundaries. -/
theorem exists_cover {d : ℕ} (hd : 2 ≤ d) {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]
    (hact : MeasurableAction d X) (hl : IsFree d X) (hm : HasMarkers d X) (n : ℕ) :
    Nonempty (Cover d X n) := by
  obtain ⟨C,hC,hD,hcov⟩ := exists_cover_markers hact hm n
  refine ⟨{
    C := C
    F := fun i x => filling (pattern hl n C i x)
    medC := hC
    medF := ?_
    covers := ?_
    connected := ?_
    coconnected := ?_
    separated := ?_
  }⟩
  · intro i S
    exact fiber_function (fun g =>
        by simpa only [mem_pattern] using region_fibMeasurable hact hl n C hC i g)
      filling S
  · intro y
    obtain ⟨i,c,hc,g,hg,hgy⟩ := (hcov y).exists
    refine ⟨i,c,hc,-g,subset_filling _ ?_,?_⟩
    · rw [mem_pattern]
      apply seed_subset_region n C i c
      refine ⟨c,rfl,-g,near_neg hg,rfl⟩
    · rw [← hgy]
      simp
  · intro i x hx
    apply filling_connected
    rw [coe_pattern]
    exact region_pattern_connected hl n C i x
  · exact fun i x hx => filling_coconnected hd _
  · intro i j x hx y hy v hv w hw g hg he
    exact region_boundaries n C hD hx hy
      (boundary_pattern (mem_pattern hl n C i x) (boundary_filling _ hv))
      (boundary_pattern (mem_pattern hl n C j y) (boundary_filling _ hw)) ⟨g,hg,he⟩

end MarksUnger
