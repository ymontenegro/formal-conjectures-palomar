/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Coordinates

/-!
# The invariant of Cerviño and Hein, as a finite sum

Cerviño and Hein use the series `Θ₁,₁`. Here it suffices to take, for each `t`, the sum of
`B(l,k)²` over the pairs of vectors of `T s ℤ⁴` with `B(l,l) + B(k,k) = t`. The form `B` is `12`
times the Euclidean inner product of the corresponding vectors of `L s a`.
-/

@[expose] public section

namespace ConwaySloane

/-- Pairs of vectors of `T s ℤ⁴` with `B(l,l) + B(k,k) = t`. -/
def pairs (s : ℤ) (a : Fin 4 → ℝ) (t : ℝ) : Set ((Fin 4 → ℤ) × (Fin 4 → ℤ)) :=
  {p | Mem s p.1 ∧ Mem s p.2 ∧ B a p.1 p.1 + B a p.2 p.2 = t}

/-- The sum of `B(l,k)²` over `pairs s a t`. -/
noncomputable def S (s : ℤ) (a : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∑ᶠ p ∈ pairs s a t, B a p.1 p.2 ^ 2

/-- A bijection preserving the inner product preserves the invariant. -/
theorem S_eq_of_bijOn {s s' : ℤ} {a a' : Fin 4 → ℝ} (e : (Fin 4 → ℤ) → Fin 4 → ℤ)
    (he : Set.BijOn e {v | Mem s v} {v | Mem s' v})
    (hB : ∀ v w, Mem s v → Mem s w → B a' (e v) (e w) = B a v w) (t : ℝ) :
    S s a t = S s' a' t := by
  refine finsum_mem_eq_of_bijOn (Prod.map e e) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨v, w⟩ ⟨hv, hw, h⟩
    refine ⟨he.mapsTo hv, he.mapsTo hw, ?_⟩
    simp only [Prod.map] at *
    rw [hB _ _ hv hv, hB _ _ hw hw, h]
  · rintro ⟨v, w⟩ ⟨hv, hw, -⟩ ⟨v', w'⟩ ⟨hv', hw', -⟩ h
    simp only [Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (he.injOn hv hv' h.1) (he.injOn hw hw' h.2)
  · rintro ⟨v, w⟩ ⟨hv, hw, h⟩
    obtain ⟨x, hx, rfl⟩ := he.surjOn hv
    obtain ⟨y, hy, rfl⟩ := he.surjOn hw
    refine ⟨(x, y), ⟨hx, hy, ?_⟩, rfl⟩
    simp only at h ⊢
    rw [← h, hB _ _ hx hx, hB _ _ hy hy]
  · rintro ⟨v, w⟩ ⟨hv, hw, -⟩
    simp only [Prod.map]
    rw [hB _ _ hv hw]

lemma B_self_nonneg {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (v : Fin 4 → ℤ) : 0 ≤ B a v v :=
  Finset.sum_nonneg fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (ha i).le (mul_self_nonneg _)

lemma finite_ball {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (t : ℝ) :
    {v : Fin 4 → ℤ | B a v v ≤ t}.Finite := by
  refine (Set.finite_Icc (fun i => -⌈t / a i⌉) (fun i => ⌈t / a i⌉)).subset fun v hv => ?_
  have key : ∀ i, |v i| ≤ ⌈t / a i⌉ := by
    intro i
    have h1 : a i * v i * v i ≤ t := by
      refine le_trans ?_ hv
      refine Finset.single_le_sum (f := fun i => a i * v i * v i) (fun j _ => ?_)
        (Finset.mem_univ i)
      rw [mul_assoc]; exact mul_nonneg (ha j).le (mul_self_nonneg _)
    have h2 : ((v i * v i : ℤ) : ℝ) ≤ t / a i := by
      rw [le_div_iff₀ (ha i)]; push_cast; linarith
    have h3 : v i * v i ≤ ⌈t / a i⌉ := by exact_mod_cast h2.trans (Int.le_ceil _)
    refine le_trans ?_ h3
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (v i)).eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith
  exact ⟨fun i => (abs_le.1 (key i)).1, fun i => (abs_le.1 (key i)).2⟩

lemma finite_pairs {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (s : ℤ) (t : ℝ) :
    (pairs s a t).Finite := by
  refine ((finite_ball ha t).prod (finite_ball ha t)).subset ?_
  rintro ⟨v, w⟩ ⟨-, -, h⟩
  have := B_self_nonneg ha v
  have := B_self_nonneg ha w
  simp only at h
  constructor <;> simp only [Set.mem_ofPred_eq] <;> linarith

end ConwaySloane
