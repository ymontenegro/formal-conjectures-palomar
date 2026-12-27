/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverMarkers

/-!
# Recursive construction of the regions

Absorption from larger to smaller scales, and separation between regions.
-/

@[expose] public noncomputable section

open Set
namespace MarksUnger.CoverAux
variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

/-- Absorb the families `Z (m-1), …, Z 0` in this order, with the radii `r (m-1), …, r 0`. -/
def Absorptions (r : ℕ → ℕ) (Z : ℕ → Set (Set X)) : ℕ → Set X → Set X
  | 0, S => S
  | m+1, S => Absorptions r Z m (Absorb (d := d) (r m) S (Z m))

lemma absorptions_congr {r : ℕ → ℕ} {Z W : ℕ → Set (Set X)} {m : ℕ}
    (h : ∀ k < m, Z k = W k) (S : Set X) :
    Absorptions (d := d) r Z m S = Absorptions (d := d) r W m S := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    simp only [Absorptions, h m (by omega)]
    exact ih (fun k hk => h k (by omega)) _

lemma subset_absorptions (r : ℕ → ℕ) (Z : ℕ → Set (Set X)) (m : ℕ) (S : Set X) :
    S ⊆ Absorptions (d := d) r Z m S := by
  induction m generalizing S with
  | zero => exact subset_rfl
  | succ m ih => exact (subset_absorb _ _ _).trans (ih _)

theorem absorptions_bound {r : ℕ → ℕ} {Z : ℕ → Set (Set X)} {m : ℕ}
    (hd : ∀ k < m, ∀ R ∈ Z k, DiamLE (d := d) (r k) R) (S : Set X) :
    Absorptions (d := d) r Z m S ⊆ Ball (d := d) (3 * ∑ k ∈ Finset.range m, r k) S := by
  induction m generalizing S with
  | zero => exact subset_ball _ _
  | succ m ih =>
    have h := (ih (fun k hk => hd k (by omega)) (Absorb (r m) S (Z m))).trans
      ((ball_mono (absorb_bound (hd m (by omega)))).trans (ball_ball _))
    simpa only [Absorptions, Finset.sum_range_succ, mul_add, add_comm] using h

theorem absorptions_dichotomy {r : ℕ → ℕ} {Z : ℕ → Set (Set X)} {m t : ℕ}
    (hd : ∀ k < m, ∀ R ∈ Z k, DiamLE (d := d) (r k) R)
    (hs : ∀ k < m, ∀ U ∈ Z k, ∀ V ∈ Z k, U ≠ V → Far (d := d) (2*r k) U V)
    (ht : ∀ k < m, t + 3 * (∑ l ∈ Finset.range k, r l) ≤ r k)
    (S : Set X) {k : ℕ} (hk : k < m) {R : Set X} (hR : R ∈ Z k) :
    Ball (d := d) (r k) R ⊆ Absorptions (d := d) r Z m S ∨
      Far (d := d) t R (Absorptions (d := d) r Z m S) := by
  induction m generalizing S with
  | zero => omega
  | succ m ih =>
    change Ball (r k) R ⊆ Absorptions r Z m (Absorb (r m) S (Z m)) ∨
      Far t R (Absorptions r Z m (Absorb (r m) S (Z m)))
    by_cases hkm : k = m
    · subst k
      exact dichotomy_persists (ht m (by omega)) (subset_absorptions r Z m _)
        (absorptions_bound (m := m) (fun k hk => hd k (by omega)) _)
        (absorb_dichotomy hR (hs m (by omega)))
    · exact ih (fun k hk => hd k (by omega)) (fun k hk => hs k (by omega))
        (fun k hk => ht k (by omega)) _ (by omega)

/-- The region of the marker `x` at level `i`: a ball around `x` that absorbs, from larger to
smaller scales, the regions of lower level close to it. -/
def region (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) : Set X :=
  Absorptions (d := d) (scale n)
    (fun k => if _h : k < i then {R | ∃ c ∈ C k, R = region n C k c} else ∅)
    i (Ball (d := d) (scale n i / 4) {x})
termination_by i

/-- The regions of level `i`. -/
def family (n : ℕ) (C : ℕ → Set X) (i : ℕ) : Set (Set X) :=
  {R | ∃ c ∈ C i, R = region (d := d) n C i c}

lemma region_eq (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    region (d := d) n C i x = Absorptions (d := d) (scale n) (family (d := d) n C) i
      (Ball (d := d) (scale n i / 4) {x}) := by
  rw [region]
  exact absorptions_congr (fun k hk => by simp only [hk, dite_true]; rfl) _

/-- A bound for the distance from a marker to the points of its region. -/
def reach (n i : ℕ) : ℕ := scale n i / 4 + 3 * ∑ k ∈ Finset.range i, scale n k

theorem region_diam_bound (n : ℕ) (C : ℕ → Set X) (i : ℕ) :
    (∀ x, region (d := d) n C i x ⊆ Ball (d := d) (reach n i) {x}) ∧
    (∀ x, DiamLE (d := d) (scale n i) (region (d := d) n C i x)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hd : ∀ k < i, ∀ R ∈ family (d := d) n C k, DiamLE (d := d) (scale n k) R := by
      rintro k hk R ⟨c,hc,rfl⟩
      exact (ih k hk).2 c
    have hb : ∀ x, region (d := d) n C i x ⊆ Ball (d := d) (reach n i) {x} := by
      intro x
      rw [region_eq]
      exact (absorptions_bound hd _).trans (ball_ball _)
    refine ⟨hb, fun x a ha b hb' => ?_⟩
    obtain ⟨z,hz,ha⟩ := hb x ha
    have hz : z = x := hz
    subst z
    obtain ⟨z,hz,hb'⟩ := hb x hb'
    have hz : z = x := hz
    subst z
    exact nearP_mono
      (by have := scale_bound n i; change reach n i + reach n i ≤ _; unfold reach; omega)
      (nearP_trans (nearP_symm ha) hb')

theorem region_finite (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    (region (d := d) n C i x).Finite :=
  (ball_finite (finite_singleton x)).subset ((region_diam_bound n C i).1 x)

theorem seed_subset_region (n : ℕ) (C : ℕ → Set X) (i : ℕ) (x : X) :
    Ball (d := d) (scale n i / 4) {x} ⊆ region (d := d) n C i x := by
  rw [region_eq]
  exact subset_absorptions _ _ _ _

theorem region_separation_same_level (n : ℕ) (C : ℕ → Set X)
    (hC : ∀ i, Discrete d (4*scale n i) (C i)) (i : ℕ) {x y : X}
    (hx : x ∈ C i) (hy : y ∈ C i) (hne : x ≠ y) :
    Far (d := d) (2*scale n i) (region (d := d) n C i x) (region (d := d) n C i y) := by
  rintro ⟨a,ha,b,hb,hab⟩
  obtain ⟨z,hz,hxa⟩ := (region_diam_bound n C i).1 x ha
  have hz : z = x := hz
  subst z
  obtain ⟨z,hz,hyb⟩ := (region_diam_bound n C i).1 y hb
  have hz : z = y := hz
  subst z
  have hxy := nearP_trans (nearP_trans hxa hab) (nearP_symm hyb)
  have hbound : reach n i + 2*scale n i + reach n i ≤ 4*scale n i := by
    have := scale_bound n i
    unfold reach
    omega
  obtain ⟨g,hg,hgy⟩ := nearP_mono hbound hxy
  exact hne ((hgy.symm.trans (hC i x hx g hg (hgy ▸ hy))).symm)

theorem family_separation (n : ℕ) (C : ℕ → Set X)
    (hC : ∀ i, Discrete d (4*scale n i) (C i)) (i : ℕ) :
    ∀ U ∈ family (d := d) n C i, ∀ V ∈ family (d := d) n C i,
      U ≠ V → Far (d := d) (2*scale n i) U V := by
  rintro U ⟨x,hx,rfl⟩ V ⟨y,hy,rfl⟩ hne
  exact region_separation_same_level n C hC i hx hy (fun h => hne (h ▸ rfl))

theorem region_dichotomy (n : ℕ) (C : ℕ → Set X)
    (hC : ∀ i, Discrete d (4*scale n i) (C i)) {k i : ℕ} (hki : k < i)
    {c : X} (hc : c ∈ C k) (x : X) :
    Ball (d := d) (scale n k) (region (d := d) n C k c) ⊆ region (d := d) n C i x ∨
      Far (d := d) (24*(n+1)) (region (d := d) n C k c) (region (d := d) n C i x) := by
  rw [region_eq n C i x]
  apply absorptions_dichotomy (k := k) (R := region (d := d) n C k c)
  · rintro k hk R ⟨c,hc,rfl⟩
    exact (region_diam_bound n C k).2 c
  · exact fun k _ => family_separation n C hC k
  · exact fun k _ => scale_collar n k
  · exact hki
  · exact ⟨c,hc,rfl⟩

end MarksUnger.CoverAux
