/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverRecursion
public import BorelCircleSquaring.CoverFilling

/-!
# Connectedness of the regions

Used in Theorem 5.5. It is proved in `X`, with paths of steps of norm 1; freeness of the action is
used only at the end, to pass to the pattern of displacements.
-/

@[expose] public noncomputable section

open Set
namespace MarksUnger.CoverAux

variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

/-- `x` and `y` are joined inside `S` by steps of norm at most 1. -/
def OrbitPath (d : ℕ) {X : Type*} [AddAction (Fin d → ℤ) X] (S : Set X) : X → X → Prop :=
  Relation.ReflTransGen fun x y => x ∈ S ∧ y ∈ S ∧ NearP (d := d) 1 x y

lemma OrbitPath.symm {S : Set X} {x y : X} (h : OrbitPath d S x y) : OrbitPath d S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, nearP_symm h.2.2⟩ ih

lemma OrbitPath.mono {S T : Set X} (hST : S ⊆ T) {x y : X} (h : OrbitPath d S x y) : OrbitPath d T x
    y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨hST h.1, hST h.2.1, h.2.2⟩

/-- A nonempty connected subset of `X`. -/
def OrbitConnected (d : ℕ) {X : Type*} [AddAction (Fin d → ℤ) X] (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, OrbitPath d S x y

lemma orbitConnected_of_center {S : Set X} {c : X} (hc : c ∈ S) (h : ∀ y ∈ S, OrbitPath d S y c) :
    OrbitConnected d S := ⟨⟨c, hc⟩, fun x hx y hy => (h x hx).trans (h y hy).symm⟩

/-- A path in `ℤᵈ` gives one in the orbit. -/
lemma orbitPath_of_pathIn {S : Set X} {x : X} {p q : Fin d → ℤ} (h : PathIn {g : Fin d →
    ℤ | g +ᵥ x ∈ S} p q) :
    OrbitPath d S (p +ᵥ x) (q +ᵥ x) := by
  obtain ⟨hp, hq, ⟨w⟩⟩ := h
  have key : ∀ a b : {g : Fin d → ℤ | g +ᵥ x ∈ S},
      ((latticeGraph d).induce {g : Fin d → ℤ | g +ᵥ x ∈ S}).Walk a b →
        OrbitPath d S (a.1 +ᵥ x) (b.1 +ᵥ x) := by
    intro a b w
    induction w with
    | nil => exact .refl
    | @cons a c b hac w ih =>
      have hac : (latticeGraph d).Adj a.1 c.1 := hac
      exact .head ⟨a.2, c.2, c.1 - a.1, fun i => by simpa using hac.2 i, by
        rw [vadd_vadd, sub_add_cancel]⟩ ih
  exact key _ _ w

/-- Inside the ball of `x`, every point is joined to `x`. -/
lemma orbitPath_center {r : ℕ} {x y : X} (h : NearP (d := d) r x y) :
    OrbitPath d (Ball (d := d) r {x}) x y := by
  obtain ⟨g, hg, rfl⟩ := h
  have := orbitPath_of_pathIn (S := Ball (d := d) r {x}) (x := x) (pathIn_box 0 g fun y hy =>
    ⟨x, rfl, y, fun i => by
      have h1 := abs_le.mp (hg i)
      have h2 := mem_uIcc.mp (hy i)
      simp only [Pi.zero_apply] at h2
      rw [abs_le]; omega, rfl⟩)
  rwa [zero_vadd] at this

/-- The ball around a connected set is connected. -/
theorem ball_connected (r : ℕ) {S : Set X} (hS : OrbitConnected d S) : OrbitConnected d
    (Ball (d := d) r S) := by
  obtain ⟨⟨c, hc⟩, h⟩ := hS
  refine orbitConnected_of_center (subset_ball r S hc) ?_
  rintro y ⟨a, ha, hay⟩
  exact ((orbitPath_center hay).mono (ball_mono (singleton_subset_iff.mpr ha))).symm.trans
    ((h a ha c hc).mono (subset_ball r S))

lemma orbitConnected_singleton (x : X) : OrbitConnected d ({x} : Set X) :=
  ⟨⟨x, rfl⟩, by rintro _ rfl _ rfl; exact .refl⟩

/-- Absorbing connected regions preserves connectedness. -/
theorem absorb_connected {r : ℕ} {S : Set X} {Z : Set (Set X)} (hS : OrbitConnected d S)
    (hZ : ∀ R ∈ Z, OrbitConnected d R) : OrbitConnected d (Absorb (d := d) r S Z) := by
  obtain ⟨⟨c, hc⟩, h⟩ := hS
  refine orbitConnected_of_center (subset_absorb r S Z hc) ?_
  rintro y (hy | ⟨R, hR, ⟨a, ha, b, hb, hab⟩, hy⟩)
  · exact (h y hy c hc).mono (subset_absorb r S Z)
  · have h1 := (ball_connected r (hZ R hR)).2 y hy a ⟨b, hb, nearP_symm hab⟩
    exact (h1.mono fun z hz => Or.inr ⟨R, hR, ⟨a, ha, b, hb, hab⟩, hz⟩).trans
      ((h a ha c hc).mono (subset_absorb r S Z))

theorem absorptions_connected {r : ℕ → ℕ} {Z : ℕ → Set (Set X)} {m : ℕ}
    (hZ : ∀ k < m, ∀ R ∈ Z k, OrbitConnected d R) {S : Set X} (hS : OrbitConnected d S) :
    OrbitConnected d (Absorptions (d := d) r Z m S) := by
  induction m generalizing S with
  | zero => exact hS
  | succ m ih =>
    exact ih (fun k hk => hZ k (by omega)) (absorb_connected hS (hZ m (by omega)))

theorem region_connected (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    OrbitConnected d (region (d := d) n C i x) := by
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    rw [region_eq]
    refine absorptions_connected ?_ (ball_connected _ (orbitConnected_singleton x))
    rintro k hk R ⟨c, _, rfl⟩
    exact ih k hk c

/-- For a free action, the pattern of a connected set is connected in `ℤᵈ`. -/
theorem pattern_connected (hl : IsFree d X) {S : Set X} {x : X} (hS : OrbitConnected d S)
    (hne : ∃ g : Fin d → ℤ, g +ᵥ x ∈ S) :
    ((latticeGraph d).induce {g : Fin d → ℤ | g +ᵥ x ∈ S}).Connected := by
  have up : ∀ p : Fin d → ℤ, p +ᵥ x ∈ S → ∀ y, OrbitPath d S (p +ᵥ x) y →
      ∃ q : Fin d → ℤ, q +ᵥ x = y ∧ PathIn {g : Fin d → ℤ | g +ᵥ x ∈ S} p q := by
    intro p hp y h
    induction h with
    | refl => exact ⟨p, rfl, PathIn.refl hp⟩
    | tail _ h ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      obtain ⟨h1, h2, k, hk, rfl⟩ := h
      refine ⟨k + q, (vadd_vadd _ _ _).symm, ?_⟩
      by_cases h0 : k = 0
      · simpa [h0] using hq
      · exact hq.trans (PathIn.adj h1 (by simpa only [mem_ofPred_eq, vadd_vadd] using h2)
          ⟨fun e => h0 (by simpa using e), fun i => by simpa using hk i⟩)
  obtain ⟨g, hg⟩ := hne
  have : Nonempty {g : Fin d → ℤ | g +ᵥ x ∈ S} := ⟨⟨g, hg⟩⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨q', e, hq⟩ := up p.1 p.2 _ (hS.2 _ p.2 _ q.2)
  have : q' = q.1 := by
    have h0 : (-q.1 + q') +ᵥ x = x := by rw [← vadd_vadd, e, vadd_vadd]; simp
    have := hl _ _ h0
    rw [neg_add_eq_zero] at this; exact this.symm
  subst this
  obtain ⟨_, _, h⟩ := hq
  exact h

/-- **The regions are connected**, in the coordinates of their centre. -/
theorem region_pattern_connected (hl : IsFree d X) (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    ((latticeGraph d).induce {g : Fin d → ℤ | g +ᵥ x ∈ region (d := d) n C i x}).Connected :=
  pattern_connected hl (region_connected n C i x) ⟨0, by
    rw [zero_vadd]
    exact seed_subset_region n C i x (subset_ball _ _ rfl)⟩

end MarksUnger.CoverAux
