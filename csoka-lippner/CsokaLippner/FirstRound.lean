/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.SpecialMoments

@[expose] public section

/-!
# Exponential growth in the first round

Theorem 4.4 with forbidden edges, when the process starts from one vertex. Its invariant is
`|X_n| + |B_n| + ½ ∑ e_n(x)`.
-/

namespace CsokaLippner
variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V}
  {E : ℕ → Set (V × V)} {d k K n : ℕ} {x₀ x : V} {c₀ : ℝ}

omit [Fintype V] in
open Classical in
lemma eCount_succ : eCount G M S X K (k+1) x =
    eCount G M S X K k x + if Expanding G M S X K k x then 1 else 0 := by
  unfold eCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma sum_eCount_succ : ∑ x, eCount G M S X K (k+1) x =
    ∑ x, eCount G M S X K k x + (TE G M S X K k).ncard := by
  classical
  simp only [eCount_succ, Finset.sum_add_distrib]
  congr 1
  rw [← ncard_filter, Finset.card_filter]
  rfl

lemma Process.sum_eCount_le (H : Process G M S X E) :
    2 * ∑ x, eCount G M S X K k x ≤ (X k).ncard * (K * (K-1)) := by
  classical
  rw [← ncard_filter (A := X k), ← smul_eq_mul (Finset.card _), ← Finset.sum_const,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · exact H.cor_4_18 K k x
  · have : eCount G M S X K k x = 0 := by
      unfold eCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hE
      exact h (H.mono (Finset.mem_range.1 hm).le (H.tailSet_sub hE.1.1))
    omega

lemma IsRegular.two_le (hreg : IsRegular G d) (hd : 0 < d) (x : V) : 2 ≤ Fintype.card V := by
  classical
  have h := hreg x
  have : 0 < ed G {x} Set.univ := by omega
  unfold ed at this
  obtain ⟨e, he⟩ := Finset.card_pos.1 this
  simp only [Finset.mem_filter] at he
  exact Fintype.one_lt_card_iff.2 ⟨_, _, he.2.2.2.ne⟩

/-- The constant `c₁ = 4 d (d + 1) / c₀` is at least `8`. -/
lemma eight_le_c1 (hc₀ : 0 < c₀) (hd : 3 ≤ d) (hreg : IsRegular G d) (hexp : IsExpander G c₀)
    (x : V) :
    8 ≤ 4 * d * (d+1) / c₀ := by
  have hN : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hreg.two_le (by omega) x
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := hexp {x}
  have h2 : (ed G {x} {x}ᶜ : ℝ) ≤ d := by
    have := hreg.le_left {x} {x}ᶜ
    rw [Set.ncard_singleton, mul_one] at this
    exact_mod_cast this
  rw [Set.ncard_singleton, Nat.cast_one, mul_one] at h1
  have h3 := h1.trans h2
  rw [div_le_iff₀ (by linarith)] at h3
  rw [le_div_iff₀ hc₀]
  have h4 : c₀ ≤ 2 * d := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

/-- **Theorem 4.4** for one starting vertex. Instead of assuming that there are no short augmenting
paths, it assumes that the edges that are not forbidden end at matched vertices. -/
theorem Process.growth (hc₀ : 0 < c₀) (hd : 3 ≤ d) (hreg : IsRegular G d) (hadm : IsAdmissible G d)
    (hexp : IsExpander G c₀) (H : Process G M {x₀} X E)
    (h1 : ∀ k < n, 2 * (X k).ncard ≤ Fintype.card V)
    (h2 : ∀ k < n, ∀ u ∈ X k, ∀ v ∉ X k, G.Adj u v → (u, v) ∉ E k → ∃ w, M.Adj v w)
    (h3 : ∀ k < n, forbiddenEdges G (X k) (E k) ≤ d)
    (h4 : ∀ k < n, ed G (X k) (X k)ᶜ ≤ (d+1) * allowedEdges G (X k) (E k)) :
    16/5 * familyBound c₀ d n ≤ (X n).ncard := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * d * (d+1) / c₀ := ⟨_, rfl⟩
  have hc8 : 8 ≤ c := hc ▸ eight_le_c1 hc₀ hd hreg hexp x₀
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hcc : c * c₀ = 4 * d * (d+1) := by rw [hc]; field_simp
  have hN : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hreg.two_le (by omega) x₀
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈c⌉₊ := ⟨_, rfl⟩
  have hK1 : c ≤ K := hK ▸ Nat.le_ceil c
  have hK2 : (K:ℝ) < c + 1 := hK ▸ Nat.ceil_lt_add_one (by linarith)
  have hKpos : 1 ≤ K := by
    have : (0:ℝ) < K := by linarith
    exact_mod_cast this
  let I : ℕ → ℝ := fun k => (X k).ncard + (BothSet G M {x₀} X k).ncard +
    (∑ x, eCount G M {x₀} X K k x : ℕ) / 2
  have hBX : ∀ k, ((BothSet G M {x₀} X k).ncard : ℝ) ≤ (X k).ncard := fun k => by
    exact_mod_cast Set.ncard_le_ncard bothSet_sub (Set.toFinite _)
  have hup : ∀ k, I k ≤ 5/16 * c^2 * (X k).ncard := by
    intro k
    have e1 : (2:ℝ) * (∑ x, eCount G M {x₀} X K k x : ℕ) ≤ (X k).ncard * (K * (K-1)) := by
      have := H.sum_eCount_le (K := K) (k := k)
      have h' : ((2 * ∑ x, eCount G M {x₀} X K k x : ℕ) : ℝ) ≤
        ((X k).ncard * (K * (K-1)) : ℕ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hKpos] at h' ⊢
      exact h'
    have e2 : (K:ℝ) * (K-1) ≤ (c+1) * c := by nlinarith
    have e3 : (0:ℝ) ≤ (X k).ncard := Nat.cast_nonneg _
    have e4 := mul_le_mul_of_nonneg_left e2 e3
    have e5 : (0:ℝ) ≤ (X k).ncard * (c^2/16 - c/4 - 2) := mul_nonneg e3 (by nlinarith)
    have e6 := hBX k
    simp only [I]
    nlinarith
  have hstep : ∀ k < n, I k * (1 + 1/(2*c^3)) ≤ I (k+1) := by
    intro k hk
    have s := H.step (K := K) hreg hadm (h1 k hk) (h2 k hk) (h3 k hk)
    have tb := H.TB_card (K := K) (k := k)
    have sR : (allowedEdges G (X k) (E k) : ℝ) + 2 * (d * (X k).ncard) +
        2 * (d * (BothSet G M {x₀} X k).ncard) ≤ 2 * (d * (X (k+1)).ncard) +
        2 * (d * (BothSet G M {x₀} X (k+1)).ncard) + d * (TE G M {x₀} X K k).ncard +
        d * (TB G M {x₀} X K k).ncard := by exact_mod_cast s
    have tbR : (K:ℝ) * (TB G M {x₀} X K k).ncard ≤ (BothSet G M {x₀} X k).ncard := by
      exact_mod_cast tb
    have hI : I (k+1) - I k = (X (k+1)).ncard - (X k).ncard + ((BothSet G M {x₀} X (k+1)).ncard -
        (BothSet G M {x₀} X k).ncard) + (TE G M {x₀} X K k).ncard / 2 := by
      simp only [I, sum_eCount_succ]; push_cast; ring
    have ex := (hexp (X k)).trans (show (ed G (X k) (X k)ᶜ : ℝ) ≤
        (d+1) * allowedEdges G (X k) (E k) by
      exact_mod_cast h4 k hk)
    have hhalf : (2:ℝ) * (X k).ncard ≤ Fintype.card V := by exact_mod_cast h1 k hk
    have a0 : (0:ℝ) ≤ (X k).ncard := Nat.cast_nonneg _
    have t0 : (0:ℝ) ≤ (TB G M {x₀} X K k).ncard := Nat.cast_nonneg _
    have hb := hBX k
    have hu := hup k
    set a : ℝ := ((X k).ncard : ℝ)
    set t : ℝ := ((TB G M {x₀} X K k).ncard : ℝ)
    set f : ℝ := (allowedEdges G (X k) (E k) : ℝ)
    have ex2 : c₀ * a / 2 ≤ (d+1) * f := by
      refine le_trans ?_ ex
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hc₀.le a0]
    have ex3 : 2 * d * a ≤ c * f := by
      have h5 : c * (c₀ * a / 2) ≤ c * ((d+1) * f) := mul_le_mul_of_nonneg_left ex2 (by linarith)
      have h6 : c * (c₀ * a / 2) = (d+1) * (2 * d * a) := by
        calc c * (c₀ * a / 2) = (c * c₀) * a / 2 := by ring
          _ = _ := by rw [hcc]; ring
      have h7 : (d+1) * (2 * d * a) ≤ (d+1) * (c * f) := by rw [← h6]; linarith
      exact le_of_mul_le_mul_left h7 (by linarith)
    have tb2 : c * t ≤ a := (mul_le_mul_of_nonneg_right hK1 t0).trans (tbR.trans hb)
    have hΔ : a ≤ 2 * c * (I (k+1) - I k) := by
      have h5 : f ≤ 2 * d * (I (k+1) - I k) + d * t := by rw [hI]; linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c by linarith)
      have h7 := mul_le_mul_of_nonneg_left tb2 (show (0:ℝ) ≤ d by linarith)
      have h8 : (d:ℝ) * a ≤ d * (2 * c * (I (k+1) - I k)) := by nlinarith
      exact le_of_mul_le_mul_left h8 (by linarith)
    have c3 : 0 < c^3 := by positivity
    have h9 : I k ≤ 2 * c^3 * (I (k+1) - I k) := by
      have h10 : c^2 * a ≤ c^2 * (2 * c * (I (k+1) - I k)) :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      have h11 : 0 ≤ c^2 * a := by positivity
      nlinarith
    have h12 : I k * (1/(2*c^3)) ≤ I (k+1) - I k := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hI0 : 1 ≤ I 0 := by
    have : (X 0).ncard = 1 := by rw [H.zero]; simp
    simp only [I, this]
    have : (0:ℝ) ≤ (BothSet G M {x₀} X 0).ncard := Nat.cast_nonneg _
    have : (0:ℝ) ≤ (∑ x, eCount G M {x₀} X K 0 x : ℕ) := Nat.cast_nonneg _
    push_cast at *
    linarith
  have hr : (0:ℝ) ≤ 1 + 1/(2*c^3) := by positivity
  have hpow : ∀ k ≤ n, (1 + 1/(2*c^3))^k ≤ I k := by
    intro k
    induction k with
    | zero => intro _; simpa using hI0
    | succ k ih =>
      intro hk
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) hr).trans (hstep k (by omega))
  have hfin := (hpow n le_rfl).trans (hup n)
  have e1 : c₀ = 4 * d * (d+1) / c := by
    rw [eq_div_iff (by linarith), mul_comm]; exact hcc
  have hfb : familyBound c₀ d n = 1/c^2 * (1 + 1/(2*c^3))^n := by
    unfold familyBound
    rw [e1]
    have hdpos : (0:ℝ) < d := by linarith
    congr 1
    · field_simp; ring
    · congr 2; field_simp; ring
  rw [hfb]
  have c2 : 0 < c^2 := by positivity
  rw [show 16/5 * (1/c^2 * (1 + 1/(2*c^3))^n) = 16/5 * (1 + 1/(2*c^3))^n / c^2 by ring,
    div_le_iff₀ c2]
  linarith

end CsokaLippner
