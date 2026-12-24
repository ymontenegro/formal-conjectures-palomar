/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoTough.Block
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases

/-!
# No Hamilton path or cycle

Theorem 3 of the paper for `H = L`, and its variant for cycles in Remark 1.
-/

public section

namespace Toughness.Impl

open SimpleGraph

/-- Let `pos` number the vertices along a path, from `0` to `N`. A position in a copy of `L` is bad
if it is an end of the path or next to a vertex of `T`. If a set `B` with `|B| < m` contains all bad
positions, then some copy has none, and `no_local` applies to it. -/
theorem no_numbering {l m : ℕ} (pos : Vert l m → ℤ) (N : ℤ) (hinj : Function.Injective pos)
    (hs : ∀ v, pos v ≠ N → ∃ w, (bbv l m).Adj v w ∧ pos w = pos v + 1)
    (hq : ∀ v, pos v ≠ 0 → ∃ w, (bbv l m).Adj v w ∧ pos w = pos v - 1)
    (B : Finset ℤ) (hB : B.card < m)
    (hb : ∀ c : Fin m × Fin 8, (pos (.inr c) = 0 ∨ pos (.inr c) = N ∨
      ∃ k, pos (.inr c) = pos (.inl k) + 1 ∨ pos (.inr c) = pos (.inl k) - 1) →
      pos (.inr c) ∈ B) : False := by
  by_cases hgood : ∃ i : Fin m, ∀ x, pos (.inr (i, x)) ∉ B
  · obtain ⟨i, hi⟩ := hgood
    refine no_local (fun x => pos (.inr (i, x)))
      (fun x y h => by simpa using hinj h) ?_ ?_
    · intro x hx
      obtain ⟨w, hw, hw'⟩ := hs (.inr (i, x)) (fun h => hi x (hb _ (.inr (.inl h))))
      rcases w with k | ⟨j, y⟩
      · exact absurd (hb (i, x) (.inr (.inr ⟨k, .inr (by omega)⟩))) (hi x)
      · rcases hw with ⟨h1, h2⟩ | ⟨_, h2, _⟩
        · obtain rfl : i = j := h1
          exact ⟨y, h2, hw'⟩
        · simp [hx] at h2
    · intro x hx
      obtain ⟨w, hw, hw'⟩ := hq (.inr (i, x)) (fun h => hi x (hb _ (.inl h)))
      rcases w with k | ⟨j, y⟩
      · exact absurd (hb (i, x) (.inr (.inr ⟨k, .inl (by omega)⟩))) (hi x)
      · rcases hw with ⟨h1, h2⟩ | ⟨_, h2, _⟩
        · obtain rfl : i = j := h1
          exact ⟨y, h2, hw'⟩
        · simp [hx] at h2
  · push Not at hgood
    choose f hf using hgood
    have hcard : (Finset.univ : Finset (Fin m)).card ≤ B.card :=
      Finset.card_le_card_of_injOn (fun i => pos (.inr (i, f i))) (fun i _ => hf i)
        (fun i _ j _ h => by
          have := hinj h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          exact this.1)
    simp at hcard
    omega

/-- A Hamilton path numbers the vertices from `0`, starting at its origin. -/
theorem numbering {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.IsHamiltonian) : ∃ (pos : V → ℤ) (N : ℤ), Function.Injective pos ∧ pos a = 0 ∧
      (∀ v, 0 ≤ pos v) ∧
      (∀ v, pos v ≠ N → ∃ w, G.Adj v w ∧ pos w = pos v + 1) ∧
      (∀ v, pos v ≠ 0 → ∃ w, G.Adj v w ∧ pos w = pos v - 1) := by
  let e := hp.getVertEquiv
  have he : ∀ i, e i = p.getVert i := fun i => rfl
  have hlen := p.length_support
  have hv : ∀ v, p.getVert (e.symm v) = v := fun v => by rw [← he, e.apply_symm_apply]
  have hpos : ∀ (n : ℕ) (h : n < p.support.length), (e.symm (p.getVert n)).val = n := by
    intro n h
    have : p.getVert n = e ⟨n, h⟩ := rfl
    rw [this, e.symm_apply_apply]
  refine ⟨fun v => ((e.symm v).val : ℤ), p.length, ?_, ?_, fun v => Int.natCast_nonneg _, ?_, ?_⟩
  · intro v w h
    exact e.symm.injective (Fin.ext (Int.ofNat.inj h))
  · have := hpos 0 (by omega)
    rw [Walk.getVert_zero] at this
    exact congrArg Nat.cast this
  · intro v h
    have hlt := (e.symm v).isLt
    have h1 : (e.symm v).val < p.length := by
      have : (e.symm v).val ≠ p.length := fun h' => h (congrArg Nat.cast h')
      omega
    refine ⟨p.getVert ((e.symm v).val + 1), ?_, ?_⟩
    · have := p.adj_getVert_succ h1
      rwa [hv] at this
    · have := hpos ((e.symm v).val + 1) (by omega)
      simp only [this]; push_cast; rfl
  · intro v h
    have hlt := (e.symm v).isLt
    obtain ⟨n, hn⟩ : ∃ n, (e.symm v).val = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h' => h (congrArg Nat.cast h'))
    refine ⟨p.getVert n, ?_, ?_⟩
    · have := p.adj_getVert_succ (i := n) (by omega)
      rw [← hn, hv] at this
      exact this.symm
    · have := hpos n (by omega)
      simp only [this, hn]; push_cast; omega

/-- Theorem 3 for `H = L`. There are at most `2ℓ + 2` bad positions. -/
theorem bbv_nontraceable {l m : ℕ} (h : 2 * l + 3 ≤ m) :
    ¬ ∃ (a b : Vert l m) (p : (bbv l m).Walk a b), p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  obtain ⟨pos, N, hinj, -, -, hs, hq⟩ := numbering p hp
  let B : Finset ℤ := {0, N} ∪ (Finset.univ.image (fun k : Fin l => pos (.inl k) + 1) ∪
    Finset.univ.image (fun k : Fin l => pos (.inl k) - 1))
  refine no_numbering pos N hinj hs hq B ?_ ?_
  · have h1 := Finset.card_union_le ({0, N} : Finset ℤ)
      (Finset.univ.image (fun k : Fin l => pos (.inl k) + 1) ∪
        Finset.univ.image (fun k : Fin l => pos (.inl k) - 1))
    have h2 := Finset.card_union_le (Finset.univ.image (fun k : Fin l => pos (.inl k) + 1))
      (Finset.univ.image (fun k : Fin l => pos (.inl k) - 1))
    have h3 := Finset.card_image_le (s := Finset.univ) (f := fun k : Fin l => pos (.inl k) + 1)
    have h4 := Finset.card_image_le (s := Finset.univ) (f := fun k : Fin l => pos (.inl k) - 1)
    have h5 := Finset.card_le_two (a := (0 : ℤ)) (b := N)
    simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
    change (_ ∪ _ : Finset ℤ).card < m
    omega
  · rintro c (h | h | ⟨k, h | h⟩) <;> simp only [B, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl ⟨k, h.symm⟩)
    · exact .inr (.inr ⟨k, h.symm⟩)

/-- Remark 1 for `H = L`. Start the cycle at a vertex of `T`; there are at most `2ℓ` bad
positions. -/
theorem bbv_nonhamiltonian {l m : ℕ} (hl : 1 ≤ l) (h : 2 * l + 1 ≤ m) :
    ¬ (bbv l m).IsHamiltonian := by
  intro hG
  let k0 : Fin l := ⟨0, hl⟩
  have : Nontrivial (Vert l m) := ⟨.inl k0, .inr (⟨0, by omega⟩, 0), by simp⟩
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle (.inl k0)
  obtain ⟨pos, N, hinj, h0, hnn, hs, hq⟩ := numbering _ hp.isHamiltonian_dropLast
  let A : Finset (Fin l) := Finset.univ.erase k0
  let B : Finset ℤ := {1, N} ∪ (A.image (fun k : Fin l => pos (.inl k) + 1) ∪
    A.image (fun k : Fin l => pos (.inl k) - 1))
  have hne : ∀ c, pos (.inr c) ≠ 0 := fun c hc => by
    have := hinj (hc.trans h0.symm)
    simp at this
  refine no_numbering pos N hinj hs hq B ?_ ?_
  · have h1 := Finset.card_union_le ({1, N} : Finset ℤ)
      (A.image (fun k : Fin l => pos (.inl k) + 1) ∪ A.image (fun k : Fin l => pos (.inl k) - 1))
    have h2 := Finset.card_union_le (A.image (fun k : Fin l => pos (.inl k) + 1))
      (A.image (fun k : Fin l => pos (.inl k) - 1))
    have h3 := Finset.card_image_le (s := A) (f := fun k : Fin l => pos (.inl k) + 1)
    have h4 := Finset.card_image_le (s := A) (f := fun k : Fin l => pos (.inl k) - 1)
    have h5 := Finset.card_le_two (a := (1 : ℤ)) (b := N)
    have h6 : A.card = l - 1 := by simp [A]
    change (_ ∪ _ : Finset ℤ).card < m
    omega
  · intro c hc
    simp only [B, A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hc with h | h | ⟨k, h | h⟩
    · exact absurd h (hne c)
    · exact .inl (.inr h)
    · by_cases hk : k = k0
      · subst hk; exact .inl (.inl (by omega))
      · exact .inr (.inl ⟨k, hk, h.symm⟩)
    · by_cases hk : k = k0
      · subst hk; have := hnn (.inr c); omega
      · exact .inr (.inr ⟨k, hk, h.symm⟩)

end Toughness.Impl
