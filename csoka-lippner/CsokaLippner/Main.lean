/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.Constants
public import CsokaLippner.SecondRound
public import CsokaLippner.Statement

@[expose] public section

/-!
# The theorem

The second round is applied to one half of the free vertices, and the result is stated for graphs on
`Fin n`.
-/

namespace CsokaLippner
open Classical Real

/-- The sets `X n` without forbidden edges. -/
def unrestricted {V : Type*} (G M : SimpleGraph V) (S : Set V) : ℕ → Set V
  | 0 => S
  | k+1 => grow G M S (unrestricted G M S k) k ∅

/-- The theorem on an arbitrary finite type. -/
theorem exists_short_path {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G M : SimpleGraph V),
    Even (Fintype.card V) → IsRegular G d → IsAdmissible G d → IsExpander G c₀ → IsMatching G M →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < Fintype.card V →
    ε * Fintype.card V ≤ ({v | ∀ w, ¬ M.Adj v w} : Set V).ncard →
    ∃ l : ℕ, (l : ℝ) ≤ C * log (2/ε) ^ 3 ∧ l % 2 = 1 ∧
      ∃ u v, (∀ w, ¬ M.Adj u w) ∧ (∀ w, ¬ M.Adj v w) ∧ AltReach G M 0 Set.univ u v l := by
  obtain ⟨C, hC, hmain⟩ := exists_constants hc hd
  refine ⟨C, hC, fun V _ G M hN hreg hadm hexp hM ε hε hε1 hNp hfree => ?_⟩
  set U : Set V := {v | ∀ w, ¬ M.Adj v w} with hU
  have hUe : Even U.ncard := by
    have h1 : Even Uᶜ.ncard := by
      refine even_of_matched hM fun v hv => ?_
      have : ∃ w, M.Adj v w := by simpa [hU] using hv
      obtain ⟨w, hw⟩ := this
      exact ⟨w, fun h => h v hw.symm, hw⟩
    have h2 := Set.ncard_add_ncard_compl U
    rw [Nat.card_eq_fintype_card] at h2
    rw [← h2, Nat.even_add] at hN
    exact hN.2 h1
  obtain ⟨s, hs⟩ := hUe
  have hNr : (0:ℝ) < Fintype.card V := by exact_mod_cast hNp
  have hs1 : 1 ≤ s := by
    by_contra h
    have : U.ncard = 0 := by omega
    rw [this] at hfree
    have : 0 < ε * Fintype.card V := by positivity
    simp at hfree; linarith
  obtain ⟨S, hSU, hSs⟩ := Set.exists_subset_card_eq (s := U) (n := s) (by omega)
  have hRs : (U \ S).ncard = s := by rw [Set.ncard_sdiff hSU]; omega
  have hSR : S ∪ U \ S = U := Set.union_sdiff_cancel hSU
  have H : Process G M S (unrestricted G M S) fun _ => ∅ :=
    ⟨hM, fun v hv => hSU hv, rfl, fun _ => rfl⟩
  have hsr : (0:ℝ) < s := by exact_mod_cast hs1
  have hfree' : ε * Fintype.card V ≤ 2 * s := by
    rw [hs] at hfree; push_cast at hfree; linarith
  have hratio : (Fintype.card V : ℝ) / s ≤ 2 / ε := by
    rw [div_le_div_iff₀ hsr hε]; linarith
  have hexpL : exp (log (2/ε)) = 2/ε := exp_log (by positivity)
  obtain ⟨K, hK1, hK2⟩ := hmain (log (2/ε))
    (log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith))
    (s / (2 * Fintype.card V)) (by positivity)
    (log_le_log (by positivity) (le_trans (le_of_eq (by field_simp)) hratio))
  have hff : ∀ n x, (fCount G M S (unrestricted G M S) d s n x : ℝ) ≤
      ((maxCounter c₀ d (log (2/ε)) * (maxCounter c₀ d (log (2/ε)) + 1) : ℕ) : ℝ) := by
    intro n x
    refine Nat.cast_le.2 ?_
    have := active_count (G := G) (M := M) (S := S) (X := unrestricted G M S) (d := d) (n := n)
      (x := x) (fun r => IsTough G M S (unrestricted G M S) r x ∧
          IsSmall G M S (unrestricted G M S) s r x)
      (maxCounter c₀ d (log (2/ε))) (fun r _ hr m i hc' => by
        have h1 : max s 2 * (family G M S (unrestricted G M S) r x).ncard < Fintype.card V := hr.2
        have h2 : 2 * (family G M S (unrestricted G M S) r x).ncard < Fintype.card V :=
          (Nat.mul_le_mul_right _ (le_max_right s 2)).trans_lt h1
        have h3 : s * (family G M S (unrestricted G M S) r x).ncard < Fintype.card V :=
          (Nat.mul_le_mul_right _ (le_max_left s 2)).trans_lt h1
        obtain ⟨g1, g2⟩ := Process.cor_4_23 hc hd hN hreg hadm hexp H hc' hr.1 h2
        refine le_maxCounter hc hd ?_
        rw [hexpL]
        refine (g1.trans (Nat.cast_le.2 g2)).trans (le_trans ?_ hratio)
        rw [le_div_iff₀ hsr, mul_comm]
        exact_mod_cast h3.le)
    unfold fCount
    convert this
  obtain ⟨l, hl, hodd, u, hu, v, hv, hP⟩ := second_round hc hc1 hd hreg hexp H
    Set.disjoint_sdiff_right (fun v hv => hv.1) (fun v hv => by rw [hSR]; exact hv) hSs hRs hs1
    _ hff K hK1
  refine ⟨l, le_trans (by exact_mod_cast hl) hK2, hodd, u, v, hSU hu, ?_, hP⟩
  rw [hSR] at hv; exact hv

open scoped Classical in
/-- The two ways of counting the edges that leave a set agree. -/
lemma ed_boundary {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ed G (A : Set (Fin n)) (A : Set (Fin n))ᶜ = boundary G A := by
  unfold ed boundary
  congr 1; ext e
  simp [and_assoc]

/-- The theorem in the form of `Challenge.lean`. -/
theorem Main.short_augmenting_path :
    ∀ c₀ : ℝ, 0 < c₀ → ∀ d : ℕ, 3 ≤ d →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Even n →
    ∀ G M : SimpleGraph (Fin n),
    (∀ v, (Finset.univ.filter fun w => G.Adj v w).card = d) →
    (∀ A : Finset (Fin n), c₀ * A.card * (n - (A.card : ℝ)) / n ≤ boundary G A) →
    matching G M → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ε * n ≤ (Finset.univ.filter (free M)).card →
    (∃ ℓ : ℕ, (ℓ : ℝ) ≤ C * (Real.log (2 / ε)) ^ 3 ∧
      ∃ p : Fin (ℓ + 1) → Fin n, augments G M p) ∨
    (∃ A : Finset (Fin n), 3 ≤ A.card ∧ A.card + 1 < n ∧ Odd A.card ∧ boundary G A ≤ d) := by
  intro c₀ hc d hd
  obtain ⟨C, hC, hmain⟩ := exists_short_path (c₀ := min c₀ 1) (lt_min hc one_pos)
      (min_le_right _ _) hd
  refine ⟨C, hC, fun n hn hne G M hreg hexp hM ε hε hε1 hfree => ?_⟩
  by_cases hodd : ∃ A : Finset (Fin n), 3 ≤ A.card ∧ A.card + 1 < n ∧ Odd A.card ∧ boundary G A ≤ d
  · exact Or.inr hodd
  left
  push Not at hodd
  have hcoe : ∀ A : Set (Fin n), ((A.toFinset : Finset (Fin n)) : Set (Fin n)) = A := by simp
  have hcard : ∀ A : Set (Fin n), A.toFinset.card = A.ncard := fun A =>
    (Set.ncard_eq_toFinset_card' A).symm
  have hbd : ∀ A : Set (Fin n), ed G A Aᶜ = boundary G A.toFinset := fun A => by
    rw [← ed_boundary, hcoe]
  obtain ⟨l, hl, hlodd, u, v, hu, hv, p, hp, rfl, rfl, -⟩ := hmain (Fin n) G M (by simpa using hne)
    (fun v => by
      rw [← hreg v]
      unfold ed
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Set.mem_univ] at h ⊢
        exact h.1 ▸ h.2
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Set.mem_univ] at h h'
        exact Prod.ext (h.1.trans h'.1.symm) e
      · intro b h
        exact ⟨(v, b), by simpa using h, rfl⟩)
    (fun A h1 h2 h3 => by
      rw [hbd]
      rw [Fintype.card_fin] at h3
      exact hodd A.toFinset (by rwa [hcard]) (by rw [hcard]; omega) (by rwa [hcard]))
    (fun A => by
      have h1 := hexp A.toFinset
      rw [hcard] at h1
      rw [hbd, Fintype.card_fin]
      refine le_trans ?_ h1
      have h2 : (A.ncard : ℝ) ≤ n := by
        have := Set.ncard_le_card A
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
        exact_mod_cast this
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (Nat.cast_nonneg _)) (by linarith)) (Nat.cast_nonneg _))
    hM ε hε hε1 (by simpa using hn) (by
      rw [Fintype.card_fin]
      refine hfree.trans (le_of_eq ?_)
      rw [← ncard_filter]
      congr!)
  refine ⟨l, hl, fun i => p i, by omega, Nat.odd_iff.2 hlodd, ?_, hu, hv, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.1 i (by omega) j (by omega) hij)
  · intro i
    simpa using hp.2 i i.2

end CsokaLippner
