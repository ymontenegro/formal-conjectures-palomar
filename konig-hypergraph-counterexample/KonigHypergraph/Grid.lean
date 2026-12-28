/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.Regular

/-!
# Example: the grid `ℤ²`

The square grid, directed from the even vertices to the odd ones, is connected, 4-regular and
one-ended.
-/

@[expose] public section

namespace InfiniteLucchesiYounger

namespace Grid
open SimpleGraph

/-- An edge is an even vertex together with one of the four directions. -/
abbrev Edge : Type := {p : ℤ × ℤ // Even (p.1 + p.2)} × Fin 4

def dir : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]
def tl (e : Edge) : ℤ × ℤ := e.1.1
def hd (e : Edge) : ℤ × ℤ := e.1.1 + dir e.2
def evens : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)}

lemma parity_dir (p : ℤ × ℤ) (i : Fin 4) :
    Even ((p + dir i).1 + (p + dir i).2) ↔ ¬ Even (p.1 + p.2) := by
  fin_cases i <;> simp [dir, Int.even_iff] <;> omega

lemma parity_dir_sub (p : ℤ × ℤ) (i : Fin 4) :
    Even ((p - dir i).1 + (p - dir i).2) ↔ ¬ Even (p.1 + p.2) := by
  have := parity_dir (p - dir i) i
  rw [sub_add_cancel] at this; tauto

lemma dir_injective : Function.Injective dir := by decide

lemma bip (e : Edge) : tl e ∈ evens ∧ hd e ∉ evens :=
  ⟨e.1.2, fun h => (parity_dir e.1.1 e.2).1 h e.1.2⟩

lemma regular : IsRegular tl hd 4 := by
  intro v
  have key : ∀ f : Fin 4 → Edge, Function.Injective f → (Set.range f).encard = ((4 : ℕ) : ℕ∞) := by
    intro f hf
    rw [← Set.image_univ, hf.encard_image, Set.encard_univ]; simp
  by_cases hv : v ∈ evens
  · rw [star_of_mem bip hv, ← key (fun i => (⟨v, hv⟩, i)) fun i j h => congrArg Prod.snd h]
    congr 1; ext ⟨⟨p, hp⟩, i⟩
    simp only [tl, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, Prod.mk.injEq,
      exists_eq_right]
    exact eq_comm.trans Subtype.mk_eq_mk.symm
  · rw [star_of_notMem bip hv,
      ← key (fun i => (⟨v - dir i, (parity_dir_sub v i).2 hv⟩, i)) fun i j h => congrArg Prod.snd h]
    congr 1; ext ⟨⟨p, hp⟩, i⟩
    simp only [hd, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, Prod.mk.injEq,
      Subtype.mk.injEq, exists_eq_right]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp

lemma adj_dir (p : ℤ × ℤ) (i : Fin 4) : (underlying tl hd).Adj p (p + dir i) := by
  rw [underlying_adj]
  refine ⟨fun h => ?_, ?_⟩
  · have := parity_dir p i; rw [← h] at this; tauto
  · by_cases hp : Even (p.1 + p.2)
    · exact Or.inl ⟨(⟨p, hp⟩, i), rfl, rfl⟩
    · refine Or.inr ⟨(⟨p + dir i, (parity_dir p i).2 hp⟩, i + 2), rfl, ?_⟩
      fin_cases i <;> ext <;> simp [hd, dir]

variable {K : Set (ℤ × ℤ)}

/-- A line that avoids `K` lies in a single component. -/
lemma reach_line (f : ℤ → ℤ × ℤ) (i : Fin 4) (hf : ∀ x, f (x + 1) = f x + dir i)
    (h : ∀ x, f x ∉ K) (x x' : ℤ) :
    ((underlying tl hd).induce Kᶜ).Reachable ⟨f x, h x⟩ ⟨f x', h x'⟩ := by
  have up : ∀ (x : ℤ) (k : ℕ),
      ((underlying tl hd).induce Kᶜ).Reachable ⟨f x, h x⟩ ⟨f (x + k), h _⟩ := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      change (underlying tl hd).Adj (f (x + k)) (f (x + (k + 1 : ℕ)))
      rw [show x + ((k + 1 : ℕ) : ℤ) = x + k + 1 by push_cast; ring, hf]
      exact adj_dir _ _
  rcases le_total x x' with hx | hx
  · obtain ⟨k, rfl⟩ := Int.le.dest hx; exact up x k
  · obtain ⟨k, rfl⟩ := Int.le.dest hx; exact (up x' k).symm

lemma reach_corner (n : ℤ) (hK : ∀ p ∈ K, |p.1| < n ∧ |p.2| < n) (hn : (n, n) ∉ K)
    (p : ℤ × ℤ) (hp : p ∉ K) (hout : ¬ (|p.1| < n ∧ |p.2| < n)) :
    ((underlying tl hd).induce Kᶜ).Reachable ⟨p, hp⟩ ⟨(n, n), hn⟩ := by
  have hnn : ¬ |n| < n := not_lt.2 (le_abs_self n)
  obtain ⟨x, y⟩ := p
  have hor : ∀ y : ℤ, ¬ |y| < n → ∀ x, (x, y) ∉ K := fun y hy x h => hy (hK _ h).2
  have ver : ∀ x : ℤ, ¬ |x| < n → ∀ y, (x, y) ∉ K := fun x hx y h => hx (hK _ h).1
  by_cases hx : |x| < n
  · have hy : ¬ |y| < n := fun h => hout ⟨hx, h⟩
    exact (reach_line (fun x => (x, y)) 0 (by intro; simp [dir]) (hor y hy) x n).trans
      (reach_line (fun y => (n, y)) 1 (by intro; simp [dir]) (ver n hnn) y n)
  · exact (reach_line (fun y => (x, y)) 1 (by intro; simp [dir]) (ver x hx) y n).trans
      (reach_line (fun x => (x, n)) 0 (by intro; simp [dir]) (hor n hnn) x n)

lemma connected : (underlying tl hd).Connected := by
  have h0 : ∀ p, (underlying tl hd).Reachable p (0, 0) := fun p =>
    (reach_corner (K := ∅) 0 (by simp) (by simp) p (by simp)
      (fun h => absurd h.1 (not_lt.2 (abs_nonneg _)))).map
      (Embedding.induce (G := underlying tl hd) (∅ᶜ : Set (ℤ × ℤ))).toHom
  exact ⟨fun p q => (h0 p).trans (h0 q).symm⟩

lemma one_end : (underlying tl hd).end.encard = 1 := by
  classical
  let _ : (underlying tl hd).LocallyFinite := fun v => (regular.finite_neighborSet v).fintype
  have : Fact (underlying tl hd).Preconnected := ⟨connected.preconnected⟩
  obtain ⟨s, hs⟩ := (underlying tl hd).nonempty_ends_of_infinite
  refine Set.encard_eq_one.2 ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun s' hs' => ?_⟩⟩
  funext L
  obtain ⟨K⟩ := L
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ p ∈ (K : Set (ℤ × ℤ)), |p.1| < n ∧ |p.2| < n := by
    refine ⟨∑ p ∈ K, (|p.1| + |p.2|) + 1, fun p hp => ?_⟩
    have := Finset.single_le_sum (f := fun p : ℤ × ℤ => |p.1| + |p.2|)
      (fun p _ => by positivity) hp
    have h1 := abs_nonneg p.1; have h2 := abs_nonneg p.2
    constructor <;> omega
  have hnK : (n, n) ∉ (K : Set (ℤ × ℤ)) := fun h => absurd (hn _ h).1 (not_lt.2 (le_abs_self n))
  have key : ∀ r ∈ (underlying tl hd).end,
      r (Opposite.op K) = (underlying tl hd).componentComplMk hnK := by
    intro r hr
    have hinf := (underlying tl hd).end_componentCompl_infinite ⟨r, hr⟩ (Opposite.op K)
    have hbox : {p : ℤ × ℤ | |p.1| < n ∧ |p.2| < n}.Finite :=
      ((Set.finite_Ioo (-n) n).prod (Set.finite_Ioo (-n) n)).subset fun p hp => by
        simpa [Set.mem_prod, abs_lt] using hp
    obtain ⟨p, ⟨hpK, hp⟩, hpo⟩ := (hinf.sdiff hbox).nonempty
    exact hp.symm.trans (ConnectedComponent.eq.2 (reach_corner n hn hnK p hpK hpo))
  rw [key s hs, key s' hs']

/-- The grid satisfies all the hypotheses of `regular_bipartite`, with `d = 4`: its edges can be
partitioned into four finitary dijoins, and each of them forms an optimal pair with the stars. -/
theorem grid : ∃ M : Fin 4 → Set Edge,
    (∀ i, IsFinitaryDijoin tl hd (M i) ∧ IsOptimalPair tl hd (M i) (star tl hd '' evens)) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧ ⋃ i, M i = Set.univ := by
  obtain ⟨h, M, hM, hdis, hU⟩ := regular_bipartite_optimal _ _ tl hd evens 4 (by norm_num) bip
    connected regular (Or.inr one_end)
  exact ⟨M, fun i => ⟨(hM i).2, h _ (hM i).1⟩, hdis, hU⟩

end Grid

end InfiniteLucchesiYounger
