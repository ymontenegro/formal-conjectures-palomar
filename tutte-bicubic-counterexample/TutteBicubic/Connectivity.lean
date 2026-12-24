/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TutteBicubic.Graph

/-! # 3-connectedness from st-numberings

For each `u` we give an st-numbering of `G - u`: `s` and `t` are adjacent, every vertex other than `s`
has a neighbour with a smaller number, and every vertex other than `t` has one with a larger number.
If `w` is deleted too, vertices numbered at most as `w` descend to `s` and the others ascend to `t`. -/

@[expose] public section

namespace EllinghamHorton

open SimpleGraph

/-- The number of `x` in the numbering `P`. -/
def pos (P x : Nat) : Nat := (P >>> (6 * x)) % 64

/-- `(s, t, P)` is an st-numbering of `G - u`. -/
def isST (u : Nat) (c : Nat × Nat × Nat) : Bool :=
  !Nat.beq c.1 u && !Nat.beq c.2.1 u && (nbrs c.1).any (fun q => Nat.beq q.1 c.2.1) &&
  (List.range 54).all fun x => Nat.beq x u ||
    ((Nat.beq x c.1 ||
        (nbrs x).any fun q => !Nat.beq q.1 u && Nat.blt (pos c.2.2 q.1) (pos c.2.2 x)) &&
      (Nat.beq x c.2.1 ||
        (nbrs x).any fun q => !Nat.beq q.1 u && Nat.blt (pos c.2.2 x) (pos c.2.2 q.1)))

theorem isST_all : ∀ u < 54, isST u (stNumberings.getD u (0, 0, 0)) = true := by decide +kernel

theorem exists_st (u : Fin 54) : ∃ (s t : Fin 54) (f : Fin 54 → Nat), G.Adj s t ∧
    (∀ x, x ≠ u → x ≠ s → ∃ y, G.Adj x y ∧ y ≠ u ∧ f y < f x) ∧
    (∀ x, x ≠ u → x ≠ t → ∃ y, G.Adj x y ∧ y ≠ u ∧ f x < f y) := by
  have h := isST_all u.1 u.2
  generalize stNumberings.getD u.1 (0, 0, 0) = c at h
  obtain ⟨s, t, P⟩ := c
  have beq : ∀ a b : Nat, Nat.beq a b = true ↔ a = b := fun a b => Nat.beq_eq ▸ Iff.rfl
  have beqf : ∀ a b : Nat, Nat.beq a b = false ↔ a ≠ b := fun a b => by
    rw [← Bool.not_eq_true, beq]
  simp only [isST, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', beq, beqf, Nat.blt_eq] at h
  obtain ⟨⟨⟨hs, ht⟩, q, hq, hqt⟩, h⟩ := h
  have hs54 : s < 54 := by
    by_contra hc
    have : nbrs s = [] := by
      have hl : incidence.length ≤ s := by
        have : incidence.length = 54 := by decide +kernel
        omega
      simp [nbrs, hl]
    simp [this] at hq
  have ht54 : t < 54 := hqt ▸ (nbrs_spec s hs54 q hq).1
  refine ⟨⟨s, hs54⟩, ⟨t, ht54⟩, fun x => pos P x.1, ?_, ?_, ?_⟩
  · exact (adj_iff _ _).2 (List.mem_map.2 ⟨q, hq, hqt⟩)
  · intro x hxu hxs
    rcases h x.1 x.2 with h | ⟨h | ⟨r, hr, h1, h2⟩, -⟩
    · exact absurd (Fin.ext h) hxu
    · exact absurd (Fin.ext h) hxs
    · exact ⟨⟨r.1, (nbrs_spec _ x.2 r hr).1⟩, (adj_iff _ _).2 (List.mem_map.2 ⟨r, hr, rfl⟩),
        fun e => h1 (congrArg Fin.val e), h2⟩
  · intro x hxu hxt
    rcases h x.1 x.2 with h | ⟨-, h | ⟨r, hr, h1, h2⟩⟩
    · exact absurd (Fin.ext h) hxu
    · exact absurd (Fin.ext h) hxt
    · exact ⟨⟨r.1, (nbrs_spec _ x.2 r hr).1⟩, (adj_iff _ _).2 (List.mem_map.2 ⟨r, hr, rfl⟩),
        fun e => h1 (congrArg Fin.val e), h2⟩

/-- After deleting `u` and `w`, possibly equal, the remaining vertices reach one another. -/
theorem reachable_compl_pair (u w : Fin 54) (x y : ({u, w}ᶜ : Set (Fin 54))) :
    (G.induce ({u, w}ᶜ : Set (Fin 54))).Reachable x y := by
  obtain ⟨s, t, f, hst, hb, hsu⟩ := exists_st u
  have down : ∀ n (x : ({u, w}ᶜ : Set (Fin 54))), f x = n → f x ≤ f w →
      ∃ h : s ∈ ({u, w}ᶜ : Set (Fin 54)), (G.induce ({u, w}ᶜ : Set (Fin 54))).Reachable x ⟨s, h⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨x, hx⟩ hn hle
      by_cases hxs : x = s
      · subst hxs; exact ⟨hx, .rfl⟩
      · have hx' : x ≠ u ∧ x ≠ w := by simpa using hx
        obtain ⟨y, hxy, hyu, hy⟩ := hb x hx'.1 hxs
        have hyw : y ≠ w := by rintro rfl; exact absurd hle (by simpa using hy)
        have hym : y ∈ ({u, w}ᶜ : Set (Fin 54)) := by simp [hyu, hyw]
        obtain ⟨h, hr⟩ := ih (f y) (hn ▸ hy) ⟨y, hym⟩ rfl (hy.le.trans hle)
        exact ⟨h, (Adj.reachable (G := G.induce _) (u := ⟨x, hx⟩) (v := ⟨y, hym⟩) hxy).trans hr⟩
  have up : ∀ n (x : ({u, w}ᶜ : Set (Fin 54))), (Finset.univ.sup f) - f x = n → f w < f x →
      ∃ h : t ∈ ({u, w}ᶜ : Set (Fin 54)), (G.induce ({u, w}ᶜ : Set (Fin 54))).Reachable x ⟨t, h⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨x, hx⟩ hn hlt
      by_cases hxt : x = t
      · subst hxt; exact ⟨hx, .rfl⟩
      · have hx' : x ≠ u ∧ x ≠ w := by simpa using hx
        obtain ⟨y, hxy, hyu, hy⟩ := hsu x hx'.1 hxt
        have hlt' : f w < f x := hlt
        have hyw : y ≠ w := by rintro rfl; omega
        have hym : y ∈ ({u, w}ᶜ : Set (Fin 54)) := by simp [hyu, hyw]
        have hM : f y ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ y)
        have hn' : Finset.univ.sup f - f x = n := hn
        obtain ⟨h, hr⟩ := ih (Finset.univ.sup f - f y) (by omega) ⟨y, hym⟩ rfl
          (show f w < f y by omega)
        exact ⟨h, (Adj.reachable (G := G.induce _) (u := ⟨x, hx⟩) (v := ⟨y, hym⟩) hxy).trans hr⟩
  have bridge : ∀ (h : s ∈ ({u, w}ᶜ : Set (Fin 54))) (h' : t ∈ ({u, w}ᶜ : Set (Fin 54))),
      (G.induce ({u, w}ᶜ : Set (Fin 54))).Reachable ⟨s, h⟩ ⟨t, h'⟩ := fun h h' =>
    Adj.reachable (G := G.induce _) (u := ⟨s, h⟩) (v := ⟨t, h'⟩) hst
  rcases le_or_gt (f x) (f w) with hx | hx <;> rcases le_or_gt (f y) (f w) with hy | hy
  · obtain ⟨_, h1⟩ := down _ x rfl hx
    obtain ⟨_, h2⟩ := down _ y rfl hy
    exact h1.trans h2.symm
  · obtain ⟨m1, h1⟩ := down _ x rfl hx
    obtain ⟨m2, h2⟩ := up _ y rfl hy
    exact h1.trans ((bridge m1 m2).trans h2.symm)
  · obtain ⟨m1, h1⟩ := up _ x rfl hx
    obtain ⟨m2, h2⟩ := down _ y rfl hy
    exact h1.trans ((bridge m2 m1).symm.trans h2.symm)
  · obtain ⟨_, h1⟩ := up _ x rfl hx
    obtain ⟨_, h2⟩ := up _ y rfl hy
    exact h1.trans h2.symm

/-- `G` is 3-connected: it stays connected after deleting fewer than three vertices. -/
theorem connected_of_card_lt_three (S : Finset (Fin 54)) (hS : S.card < 3) :
    (G.induce (↑S : Set (Fin 54))ᶜ).Connected := by
  have hex : ∀ T : Finset (Fin 54), T.card < 54 → ∃ z, z ∉ T := by
    intro T hT
    by_contra hc
    push Not at hc
    have : T = Finset.univ := Finset.eq_univ_iff_forall.2 hc
    simp [this] at hT
  obtain ⟨z, hz⟩ := hex S (by omega)
  have : Nonempty ((↑S : Set (Fin 54))ᶜ : Set (Fin 54)) := ⟨⟨z, by simpa using hz⟩⟩
  refine Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  -- it suffices to enclose `S` in a pair `{u, w}` avoiding `x` and `y`
  obtain ⟨u, w, hsub, hxm, hym⟩ : ∃ u w : Fin 54, (↑S : Set (Fin 54)) ⊆ {u, w} ∧
      x ∈ ({u, w}ᶜ : Set (Fin 54)) ∧ y ∈ ({u, w}ᶜ : Set (Fin 54)) := by
    have hx' : x ∉ S := by simpa using hx
    have hy' : y ∉ S := by simpa using hy
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
    · obtain ⟨u, hu⟩ := hex {x, y} (Finset.card_le_two.trans_lt (by decide))
      rw [Finset.card_eq_zero] at h
      subst h
      refine ⟨u, u, by simp, ?_, ?_⟩ <;> simp_all [eq_comm]
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨u, u, by simp, by simpa using hx', by simpa using hy'⟩
    · obtain ⟨u, w, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨u, w, by simp, by simpa using hx', by simpa using hy'⟩
  exact (reachable_compl_pair u w ⟨x, hxm⟩ ⟨y, hym⟩).map
    (G.induceHomOfLE (Set.compl_subset_compl.2 hsub)).toHom

end EllinghamHorton
