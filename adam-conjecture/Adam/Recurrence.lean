/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Graph

@[expose] public section

namespace AdamConjecture.Example

variable {A : Finset I} {B : I → Finset J} {x y i : I} {j : J}

/-- The second step of a path removes just the chosen twin. -/
theorem right_step (hj : j ∈ B i) :
    (paths graph (pool A B) (R i j) (L y)).ncard =
    (paths graph (pool A (pop B i j)) (L (i + 5)) (L y)).ncard +
    (paths graph (pool A (pop B i j)) (L (i + 6)) (L y)).ncard := by
  have hne : ∀ k : I, k + 5 ≠ k + 6 := by decide
  rw [paths_ncard_step (pool_R.mpr hj) (by simp [R, L]) {L (i + 5), L (i + 6)},
    pool_erase_R, Finset.sum_insert (by simp [L, hne]), Finset.sum_singleton]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  · rintro (k | ⟨k, l⟩) _ ha
    · simpa [L] using (adj_RL i j k).mp ha
    · exact False.elim ha

noncomputable def leftWays (A : Finset I) (B : I → Finset J) (i y : I) : ℕ :=
  ∑ j ∈ B i, (paths graph (pool A B) (R i j) (L y)).ncard

theorem left_step (hx : x ∈ A) (hxy : x ≠ y) :
    (paths graph (pool A B) (L x) (L y)).ncard =
      leftWays (A.erase x) B x y + leftWays (A.erase x) B (x - 1) y := by
  let T (k : I) := (B k).image (R k)
  have hne : ∀ k : I, k ≠ k - 1 := by decide
  have hd : Disjoint (T x) (T (x - 1)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hw
    exact hne x (congrArg Prod.fst (Sum.inr.inj hl.symm))
  have hi (k : I) : Function.Injective (R k) :=
    fun _ _ he => congrArg Prod.snd (Sum.inr.inj he)
  rw [paths_ncard_step (pool_L.mpr hx) (by simpa [L] using hxy) (T x ∪ T (x - 1)),
    pool_erase_L, Finset.sum_union hd, Finset.sum_image (hi x).injOn,
    Finset.sum_image (hi (x - 1)).injOn]
  · rfl
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      simp
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      simp
  · rintro (k | ⟨k, l⟩) hv ha
    · exact False.elim ha
    · apply Finset.mem_union.mpr
      rcases (adj_LR x k l).mp ha with h | h
      · subst k
        exact Or.inl (Finset.mem_image.mpr ⟨l, hv, rfl⟩)
      · have hk : x - 1 = k := by rw [h, add_sub_cancel_right]
        rw [hk]
        exact Or.inr (Finset.mem_image.mpr ⟨l, hv, rfl⟩)

def allowed (A : Finset I) (k : I) : Bool := decide (k ∈ A)

def weights (B : I → Finset J) (k : I) : ℕ := (B k).card

theorem allowed_erase (A : Finset I) (x : I) :
    allowed (A.erase x) = fun k => k != x && allowed A k := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp [allowed]

theorem weights_pop (hj : j ∈ B i) :
    weights (pop B i j) = fun k => if k = i then weights B k - 1 else weights B k := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [pop, weights, Finset.card_erase_of_mem hj]
  · simp [pop, weights, hk]

/-- With enough fuel, the recursion counts exactly the simple paths.
At each type all available twins have equal contributions after removal. -/
theorem exact_count (n : ℕ) (A : Finset I) (B : I → Finset J) (x y : I)
    (h : A.card ≤ n) :
    (paths graph (pool A B) (L x) (L y)).ncard =
      walkCount n (allowed A) (weights B) x y := by
  induction n generalizing A B x with
  | zero =>
    have ha : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [paths_blocked graph _ (by simp [ha]), Set.ncard_empty, walkCount]
  | succ n ih =>
    rw [walkCount]
    by_cases hx : x ∈ A
    · rw [ite_eq_left (show allowed A x = true by simp [allowed, hx])]
      by_cases he : x = y
      · subst x
        rw [paths_self graph (pool_L.mpr hx), Set.ncard_singleton, ite_eq_left rfl]
      rw [ite_eq_right he, left_step hx he]
      have hc : (A.erase x).card ≤ n := by
        rw [Finset.card_erase_of_mem hx]
        omega
      have branch (k : I) :
          leftWays (A.erase x) B k y =
            let b' := fun l => if l = k then weights B l - 1 else weights B l
            weights B k * (walkCount n (allowed (A.erase x)) b' (k + 5) y +
              walkCount n (allowed (A.erase x)) b' (k + 6) y) := by
        let b' := fun l => if l = k then weights B l - 1 else weights B l
        let c := walkCount n (allowed (A.erase x)) b' (k + 5) y +
          walkCount n (allowed (A.erase x)) b' (k + 6) y
        calc
          _ = ∑ _j ∈ B k, c := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [right_step hj, ih _ _ _ hc, ih _ _ _ hc, weights_pop hj]
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]; rfl
      rw [branch, branch, allowed_erase]
    · rw [paths_blocked graph _ (by simpa using hx), Set.ncard_empty,
        ite_eq_right (show allowed A x ≠ true by simp [allowed, hx])]

theorem paths_count (x y : I) :
    (paths graph {R 0 0}ᶜ (L x) (L y)).ncard = count x y := by
  let B : I → Finset J := fun _ => Finset.univ
  have full : pool Finset.univ B = Set.univ := by
    ext v
    rcases v with i | ⟨i, j⟩ <;> simp [pool, B]
  have avail : allowed Finset.univ = fun _ => true := by funext k; simp [allowed]
  have w : weights B = fun _ => 6 := by funext k; simp [weights, B, J]
  have hc : {R 0 0}ᶜ = (Set.univ : Set Vertex) \ {R 0 0} := by ext; simp
  rw [hc, ← full, pool_erase_R, exact_count 10 _ _ _ _ (by decide),
    weights_pop (by simp [B]), avail, w]
  rfl

end AdamConjecture.Example
