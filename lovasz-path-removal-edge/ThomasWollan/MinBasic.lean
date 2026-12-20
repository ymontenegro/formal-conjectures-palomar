/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Fan
public import ThomasWollan.Lift
public import ThomasWollan.Rho

/-!
# Setting of the minimal counterexample (Thomas–Wollan, §2)

Instances are triples `(G, W, X)`: a graph `G` on the fixed vertex type, supported on the vertex
set `W` (`Supp G W`), and `X ⊆ W`. `MassedW G W X λ` is the paper's "`(G[W], X)` is `λ`-massed".

* `meas G W X = (|W|, ρ(W − X), |Sym2 V| − e(X))` ordered lexicographically: the paper's
  minimality conditions (5)–(7).
* `contr G u v`: the contraction `G/uv`, the vertex `u` being merged into `v`.
* `massed_of_min_sep`: if `(A, B)` violates condition (2) with `B` minimal, then `(G[B], A ∩ B)` is
  massed (used in Claims 2.1 and 2.3).
* `rho_contr_le`, `rho_le_rho_contr`: edge counts under contraction (Claim 2.3).
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

/-- `G` is supported on `W`: every edge has both ends in `W`. -/
def Supp (G : SimpleGraph V) (W : Finset V) : Prop := ∀ u v, G.Adj u v → u ∈ W

theorem Supp.left {G : SimpleGraph V} {W : Finset V} (h : Supp G W) {u v : V} (huv : G.Adj u v) :
    u ∈ W := h u v huv

theorem Supp.right {G : SimpleGraph V} {W : Finset V} (h : Supp G W) {u v : V}
    (huv : G.Adj u v) : v ∈ W := h v u huv.symm

/-- `(A, B)` separates the edges of `G`: every edge has both ends in `A` or both ends in `B`. -/
def IsSep (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)

/-- `(G[W], X)` is `λ`-massed. -/
def MassedW (G : SimpleGraph V) (W X : Finset V) (lam : ℕ) : Prop :=
  lam * (W \ X).card < rho G (W \ X) ∧
  ∀ A B : Finset V, A ∪ B = W → IsSep G A B → X ⊆ A → (A ∩ B).card < X.card →
    rho G (B \ A) ≤ lam * (B \ A).card

/-- `(A, B)` is a rigid separation of `(G[W], X)`. -/
def IsRigid (G : SimpleGraph V) (W X A B : Finset V) : Prop :=
  A ∪ B = W ∧ IsSep G A B ∧ X ⊆ A ∧ (B \ A).Nonempty ∧ LinkedL (rs G B) (A ∩ B)

/-- The number of edges with both ends in `X`. -/
noncomputable def eIn (G : SimpleGraph V) (X : Finset V) : ℕ :=
  (univ.filter (fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ y ∈ e, y ∈ X)).card

theorem eIn_le (G : SimpleGraph V) (X : Finset V) : eIn G X ≤ Fintype.card (Sym2 V) :=
  card_filter_le _ _

/-- The measure of an instance, ordered lexicographically. -/
noncomputable def meas (G : SimpleGraph V) (W X : Finset V) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (W.card, toLex (rho G (W \ X), Fintype.card (Sym2 V) - eIn G X))

theorem meas_lt_of_card {G G' : SimpleGraph V} {W W' X X' : Finset V} (h : W'.card < W.card) :
    meas G' W' X' < meas G W X := by
  unfold meas
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem meas_lt_of_rho {G G' : SimpleGraph V} {W X X' : Finset V}
    (h : rho G' (W \ X') < rho G (W \ X)) : meas G' W X' < meas G W X := by
  unfold meas
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl h)⟩)

theorem meas_lt_of_eIn {G G' : SimpleGraph V} {W X : Finset V}
    (h1 : rho G' (W \ X) = rho G (W \ X)) (h2 : eIn G X < eIn G' X) :
    meas G' W X < meas G W X := by
  unfold meas
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, ?_⟩)⟩)
  have := eIn_le G' X
  omega

/-- The induction hypothesis for the minimal counterexample. -/
def IH (α k : ℕ) (G : SimpleGraph V) (W X : Finset V) : Prop :=
  ∀ (G' : SimpleGraph V) (W' X' : Finset V), meas G' W' X' < meas G W X → Supp G' W' →
    X' ⊆ W' → X'.card ≤ 2 * k → MassedW G' W' X' (α * k) → LinkedL G' X'

/-- The contraction `G/uv`: `u` is deleted and `v` receives the neighbours of `u`. -/
abbrev contr (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ (G.Adj x y ∨ (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x))
  symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.1.symm, by
    rcases h.2.2.2 with h' | h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

theorem contr_adj {G : SimpleGraph V} {u v x y : V} :
    (contr G u v).Adj x y ↔
      x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ (G.Adj x y ∨ (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x)) :=
  Iff.rfl

/-- The clique on `S`. -/
abbrev cliq (S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cliq_adj {S : Finset V} {x y : V} : (cliq S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

/-! ### Minimal violating separations -/

/-- `(A, B)` violates condition (2) of massedness for `(H[W₀], X)`. -/
def Viol (H : SimpleGraph V) (W0 X : Finset V) (lam : ℕ) (A B : Finset V) : Prop :=
  A ∪ B = W0 ∧ IsSep H A B ∧ X ⊆ A ∧ (A ∩ B).card < X.card ∧
    lam * (B \ A).card < rho H (B \ A)

theorem exists_min_viol {H : SimpleGraph V} {W0 X : Finset V} {lam : ℕ}
    (h : ∃ A B, Viol H W0 X lam A B) :
    ∃ A B, Viol H W0 X lam A B ∧ ∀ A' B', Viol H W0 X lam A' B' → B.card ≤ B'.card := by
  obtain ⟨A, B, hAB⟩ := h
  obtain ⟨p, hp, hmin⟩ := exists_min_image (univ.filter fun p : Finset V × Finset V =>
    Viol H W0 X lam p.1 p.2) (fun p => p.2.card) ⟨(A, B), by simpa using hAB⟩
  rw [mem_filter] at hp
  exact ⟨p.1, p.2, hp.2, fun A' B' h' => hmin (A', B') (by simpa using h')⟩

theorem viol_of_not_massed {H : SimpleGraph V} {W0 X : Finset V} {lam : ℕ}
    (h1 : lam * (W0 \ X).card < rho H (W0 \ X)) (h : ¬ MassedW H W0 X lam) :
    ∃ A B, Viol H W0 X lam A B := by
  by_contra hne
  push_neg at hne
  refine h ⟨h1, fun A B hAB hs hX hc => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact hne A B ⟨hAB, hs, hX, hc, hlt⟩

/-- **Minimal violating separations give massed pieces.** -/
theorem massed_of_min_viol {H : SimpleGraph V} {W0 X A B : Finset V} {lam : ℕ}
    (hv : Viol H W0 X lam A B) (hmin : ∀ A' B', Viol H W0 X lam A' B' → B.card ≤ B'.card) :
    MassedW (rs H B) B (A ∩ B) lam := by
  obtain ⟨hAB, hsep, hXA, hord, hρ⟩ := hv
  have e1 : B \ (A ∩ B) = B \ A := by
    ext x; simp only [mem_sdiff, mem_inter]; tauto
  refine ⟨?_, ?_⟩
  · rw [e1]
    have : rho (rs H B) (B \ A) = rho H (B \ A) := by
      apply rho_congr
      intro x y hx
      rw [mem_sdiff] at hx
      constructor
      · intro h'
        exact h'.1
      · intro h'
        rcases hsep x y h' with h'' | h''
        · exact absurd h''.1 hx.2
        · exact ⟨h', h''.1, h''.2⟩
    rw [this]
    exact hρ
  · intro A'' B'' hAB'' hsep'' hX'' hord''
    by_contra hlt
    push_neg at hlt
    have hB''B : B'' ⊆ B := fun x hx => hAB'' ▸ mem_union_right _ hx
    have hv' : Viol H W0 X lam (A ∪ A'') B'' := by
      refine ⟨?_, ?_, hXA.trans subset_union_left, ?_, ?_⟩
      · rw [← hAB, ← hAB'', union_assoc]
      · intro x y hxy
        rcases hsep x y hxy with h' | h'
        · exact Or.inl ⟨mem_union_left _ h'.1, mem_union_left _ h'.2⟩
        · rcases hsep'' x y ⟨hxy, h'.1, h'.2⟩ with h'' | h''
          · exact Or.inl ⟨mem_union_right _ h''.1, mem_union_right _ h''.2⟩
          · exact Or.inr h''
      · calc ((A ∪ A'') ∩ B'').card ≤ (A'' ∩ B'').card := by
              apply card_le_card
              intro x hx
              rw [mem_inter, mem_union] at hx
              rcases hx.1 with h' | h'
              · exact mem_inter.2 ⟨hX'' (mem_inter.2 ⟨h', hB''B hx.2⟩), hx.2⟩
              · exact mem_inter.2 ⟨h', hx.2⟩
          _ < (A ∩ B).card := hord''
          _ < X.card := hord
      · have e2 : B'' \ (A ∪ A'') = B'' \ A'' := by
          ext x
          simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun h => ?_⟩
            rcases h with h | h
            · exact h2 (hX'' (mem_inter.2 ⟨h, hB''B h1⟩))
            · exact h2 h
        rw [e2]
        exact hlt.trans_le (rho_mono (rs_le H B) le_rfl)
    have hle := hmin _ _ hv'
    have hne : B'' ≠ B := by
      rintro rfl
      have hA''sub : A'' ⊆ A'' ∩ B'' := fun x hx =>
        mem_inter.2 ⟨hx, hAB'' ▸ mem_union_left _ hx⟩
      have := card_le_card (hX''.trans hA''sub)
      omega
    have := card_lt_card (ssubset_of_subset_of_ne hB''B hne)
    omega

/-! ### Edge counts under contraction -/

/-- Contracting `uv` does not increase `ρ(T)` for `T` avoiding `u` and `v`. -/
theorem rho_contr_le {G : SimpleGraph V} {u v : V} {T : Finset V} (hu : u ∉ T) (hv : v ∉ T) :
    rho (contr G u v) T ≤ rho G T := by
  rw [rho_eq, rho_eq]
  let φ : Sym2 V → Sym2 V := fun e =>
    if e ∈ G.edgeSet then e else Sym2.map (fun z => if z = v then u else z) e
  refine card_le_card_of_injOn φ ?_ ?_
  · intro e he
    rw [mem_coe] at he ⊢
    induction e using Sym2.ind with
    | _ x y =>
      rw [mk_mem_Ed, contr_adj] at he
      obtain ⟨⟨hxu, hyu, hxy, hadj⟩, hT⟩ := he
      by_cases hG : G.Adj x y
      · simp only [φ, SimpleGraph.mem_edgeSet, hG, if_true]
        exact mk_mem_Ed.2 ⟨hG, hT⟩
      · simp only [φ, SimpleGraph.mem_edgeSet, hG, if_false, Sym2.map_mk]
        rcases hadj with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact absurd h hG
        · rw [if_pos rfl, if_neg (fun h' => hxy h'.symm)]
          refine mk_mem_Ed.2 ⟨h, Or.inr ?_⟩
          rcases hT with h' | h'
          · exact absurd h' hv
          · exact h'
        · rw [if_pos rfl, if_neg hxy]
          refine mk_mem_Ed.2 ⟨h.symm, Or.inl ?_⟩
          rcases hT with h' | h'
          · exact h'
          · exact absurd h' hv
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_coe] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      rw [mk_mem_Ed, contr_adj] at he₁ he₂
      obtain ⟨⟨hx₁, hy₁, hxy₁, ha₁⟩, -⟩ := he₁
      obtain ⟨⟨hx₂, hy₂, hxy₂, ha₂⟩, -⟩ := he₂
      have key : ∀ x y, x ≠ u → y ≠ u → x ≠ y → ¬ G.Adj x y →
          (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x) →
          Sym2.map (fun z => if z = v then u else z) s(x, y) = s(u, if x = v then y else x) ∧
            (if x = v then y else x) ≠ u ∧ s(x, y) = s(v, if x = v then y else x) := by
        intro x y hx hy hxy hG h
        rcases h with ⟨hxv, -⟩ | ⟨hyv, -⟩
        · subst hxv
          have hyx : y ≠ x := hxy.symm
          refine ⟨?_, by simpa using hy, by simp⟩
          rw [Sym2.map_mk]
          simp [hyx]
        · subst hyv
          have hxy' : x ≠ y := hxy
          refine ⟨?_, by simpa [hxy'] using hx, ?_⟩
          · rw [Sym2.map_mk]
            simp [hxy', Sym2.eq_swap]
          · simp [hxy', Sym2.eq_swap]
      by_cases hG₁ : G.Adj x₁ y₁ <;> by_cases hG₂ : G.Adj x₂ y₂ <;>
        simp only [φ, SimpleGraph.mem_edgeSet, hG₁, hG₂, if_true, if_false] at heq
      · exact heq
      · exfalso
        have hk := key x₂ y₂ hx₂ hy₂ hxy₂ hG₂ (ha₂.resolve_left hG₂)
        rw [hk.1] at heq
        have : u ∈ s(x₁, y₁) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h
        · exact hx₁ h.symm
        · exact hy₁ h.symm
      · exfalso
        have hk := key x₁ y₁ hx₁ hy₁ hxy₁ hG₁ (ha₁.resolve_left hG₁)
        rw [hk.1] at heq
        have : u ∈ s(x₂, y₂) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h
        · exact hx₂ h.symm
        · exact hy₂ h.symm
      · have hk₁ := key x₁ y₁ hx₁ hy₁ hxy₁ hG₁ (ha₁.resolve_left hG₁)
        have hk₂ := key x₂ y₂ hx₂ hy₂ hxy₂ hG₂ (ha₂.resolve_left hG₂)
        rw [hk₁.1, hk₂.1] at heq
        rw [hk₁.2.2, hk₂.2.2]
        rcases Sym2.eq_iff.1 heq with ⟨-, h⟩ | ⟨h1, h2⟩
        · rw [h]
        · exact absurd h2 hk₁.2.1

/-- The vertices of `X` adjacent to `u` but not to `v` (only when `v ∈ X`). -/
noncomputable def dset (G : SimpleGraph V) (X : Finset V) (u v : V) : Finset V :=
  if v ∈ X then (nb G u ∩ X).filter (fun w => w ≠ v ∧ ¬ G.Adj v w) else ∅

/-- Contracting `uv` (`u ∉ X`) decreases `ρ(W − X)` by at most `1 + |N(u) ∩ N(v)| + d`. -/
theorem rho_le_rho_contr {G : SimpleGraph V} {W X : Finset V} {u v : V} (hS : Supp G W)
    (huv : G.Adj u v) (huX : u ∉ X) :
    rho G (W \ X) ≤ rho (contr G u v) (W.erase u \ X) + (1 + ((nb G u ∩ nb G v).card +
      (dset G X u v).card)) := by
  rw [rho_eq, rho_eq]
  set C := nb G u ∩ nb G v
  set D := dset G X u v
  set Ex : Finset (Sym2 V) := insert s(u, v) ((C ∪ D).image fun w => s(u, w)) with hEx
  have hEx_card : Ex.card ≤ 1 + (C.card + D.card) := by
    calc Ex.card ≤ ((C ∪ D).image fun w => s(u, w)).card + 1 := card_insert_le _ _
      _ ≤ (C ∪ D).card + 1 := Nat.add_le_add_right card_image_le _
      _ ≤ (C.card + D.card) + 1 := Nat.add_le_add_right (card_union_le _ _) _
      _ = 1 + (C.card + D.card) := by ring
  let ψ : Sym2 V → Sym2 V := Sym2.map fun z => if z = u then v else z
  have hsplit : Ed G (W \ X) ⊆ Ex ∪ (Ed G (W \ X)).filter (· ∉ Ex) := by
    intro e he
    by_cases h : e ∈ Ex
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
  have hinj : ((Ed G (W \ X)).filter (· ∉ Ex)).card ≤ (Ed (contr G u v) (W.erase u \ X)).card := by
    refine card_le_card_of_injOn ψ ?_ ?_
    · intro e he
      rw [mem_coe, mem_filter] at he
      rw [mem_coe]
      obtain ⟨he, hnEx⟩ := he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mk_mem_Ed] at he
        obtain ⟨hG, hT⟩ := he
        have hxW := hS.left hG
        have hyW := hS.right hG
        by_cases hxu : x = u
        · subst hxu
          have hyv : y ≠ v := fun h => hnEx (by rw [h, hEx]; exact mem_insert_self _ _)
          have hyC : y ∉ C := fun h => hnEx (mem_insert_of_mem (mem_image.2
            ⟨y, mem_union_left _ h, rfl⟩))
          have hvy : ¬ G.Adj v y := fun h => hyC (mem_inter.2 ⟨mem_nb.2 hG, mem_nb.2 h⟩)
          have hyx : y ≠ x := G.ne_of_adj hG |>.symm
          simp only [ψ, Sym2.map_mk, if_pos rfl, ↓reduceIte, if_neg hyx]
          refine mk_mem_Ed.2 ⟨contr_adj.2 ⟨G.ne_of_adj huv |>.symm, hyx, hyv.symm,
            Or.inr (Or.inl ⟨rfl, hG⟩)⟩, ?_⟩
          by_cases hvX : v ∈ X
          · right
            have hyX : y ∉ X := by
              intro hyX
              have : y ∈ D := by
                simp only [D, dset, hvX, if_true, mem_filter, mem_inter, mem_nb]
                exact ⟨⟨hG, hyX⟩, hyv, hvy⟩
              exact hnEx (mem_insert_of_mem (mem_image.2 ⟨y, mem_union_right _ this, rfl⟩))
            exact mem_sdiff.2 ⟨mem_erase.2 ⟨hyx, hyW⟩, hyX⟩
          · left
            exact mem_sdiff.2 ⟨mem_erase.2 ⟨G.ne_of_adj huv |>.symm, hS.right huv⟩, hvX⟩
        · by_cases hyu : y = u
          · subst hyu
            have hxv : x ≠ v := fun h => hnEx (by rw [h, hEx, Sym2.eq_swap]; exact mem_insert_self _ _)
            have hxC : x ∉ C := fun h => hnEx (mem_insert_of_mem (mem_image.2
              ⟨x, mem_union_left _ h, Sym2.eq_swap⟩))
            have hvx : ¬ G.Adj v x := fun h => hxC (mem_inter.2 ⟨mem_nb.2 hG.symm, mem_nb.2 h⟩)
            simp only [ψ, Sym2.map_mk, if_pos rfl, ↓reduceIte, if_neg hxu]
            refine mk_mem_Ed.2 ⟨contr_adj.2 ⟨hxu, G.ne_of_adj huv |>.symm, hxv,
              Or.inr (Or.inr ⟨rfl, hG.symm⟩)⟩, ?_⟩
            by_cases hvX : v ∈ X
            · left
              have hxX : x ∉ X := by
                intro hxX
                have : x ∈ D := by
                  simp only [D, dset, hvX, if_true, mem_filter, mem_inter, mem_nb]
                  exact ⟨⟨hG.symm, hxX⟩, hxv, hvx⟩
                exact hnEx (mem_insert_of_mem (mem_image.2 ⟨x, mem_union_right _ this,
                  Sym2.eq_swap⟩))
              exact mem_sdiff.2 ⟨mem_erase.2 ⟨hxu, hxW⟩, hxX⟩
            · right
              exact mem_sdiff.2 ⟨mem_erase.2 ⟨G.ne_of_adj huv |>.symm, hS.right huv⟩, hvX⟩
          · simp only [ψ, Sym2.map_mk, if_neg hxu, if_neg hyu]
            refine mk_mem_Ed.2 ⟨contr_adj.2 ⟨hxu, hyu, G.ne_of_adj hG, Or.inl hG⟩, ?_⟩
            rcases hT with h | h
            · exact Or.inl (mem_sdiff.2 ⟨mem_erase.2 ⟨hxu, (mem_sdiff.1 h).1⟩, (mem_sdiff.1 h).2⟩)
            · exact Or.inr (mem_sdiff.2 ⟨mem_erase.2 ⟨hyu, (mem_sdiff.1 h).1⟩, (mem_sdiff.1 h).2⟩)
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_coe, mem_filter] at he₁ he₂
      obtain ⟨he₁, hn₁⟩ := he₁
      obtain ⟨he₂, hn₂⟩ := he₂
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [mk_mem_Ed] at he₁ he₂
        -- normal form: an edge at `u` is written `s(u, w)`
        have nf : ∀ x y, G.Adj x y → s(x, y) ∉ Ex →
            (x ≠ u ∧ y ≠ u ∧ ψ s(x, y) = s(x, y)) ∨
            ∃ w, s(x, y) = s(u, w) ∧ w ≠ u ∧ w ≠ v ∧ ¬ G.Adj v w ∧ ψ s(x, y) = s(v, w) := by
          intro x y hG hn
          by_cases hxu : x = u
          · subst hxu
            have hyx : y ≠ x := (G.ne_of_adj hG).symm
            have hyv : y ≠ v := fun h => hn (by rw [h, hEx]; exact mem_insert_self _ _)
            have hvy : ¬ G.Adj v y := fun h => hn (mem_insert_of_mem (mem_image.2
              ⟨y, mem_union_left _ (mem_inter.2 ⟨mem_nb.2 hG, mem_nb.2 h⟩), rfl⟩))
            exact Or.inr ⟨y, rfl, hyx, hyv, hvy, by simp [ψ, hyx]⟩
          · by_cases hyu : y = u
            · subst hyu
              have hxv : x ≠ v := fun h => hn (by rw [h, hEx, Sym2.eq_swap]; exact mem_insert_self _ _)
              have hvx : ¬ G.Adj v x := fun h => hn (mem_insert_of_mem (mem_image.2
                ⟨x, mem_union_left _ (mem_inter.2 ⟨mem_nb.2 hG.symm, mem_nb.2 h⟩), Sym2.eq_swap⟩))
              exact Or.inr ⟨x, Sym2.eq_swap, hxu, hxv, hvx, by simp [ψ, hxu, Sym2.eq_swap]⟩
            · exact Or.inl ⟨hxu, hyu, by simp [ψ, hxu, hyu]⟩
        rcases nf x₁ y₁ he₁.1 hn₁ with ⟨hx₁, hy₁, hψ₁⟩ | ⟨w₁, e₁, hw₁u, hw₁v, hvw₁, hψ₁⟩ <;>
        rcases nf x₂ y₂ he₂.1 hn₂ with ⟨hx₂, hy₂, hψ₂⟩ | ⟨w₂, e₂, hw₂u, hw₂v, hvw₂, hψ₂⟩
        · rw [← hψ₁, ← hψ₂]; exact heq
        · exfalso
          rw [hψ₁, hψ₂] at heq
          have hG := he₁.1
          rw [← SimpleGraph.mem_edgeSet, heq, SimpleGraph.mem_edgeSet] at hG
          exact hvw₂ hG
        · exfalso
          rw [hψ₁, hψ₂] at heq
          have hG := he₂.1
          rw [← SimpleGraph.mem_edgeSet, ← heq, SimpleGraph.mem_edgeSet] at hG
          exact hvw₁ hG
        · rw [hψ₁, hψ₂] at heq
          rw [e₁, e₂]
          rcases Sym2.eq_iff.1 heq with ⟨-, h⟩ | ⟨h1, -⟩
          · rw [h]
          · exact absurd h1.symm hw₂v
  calc (Ed G (W \ X)).card ≤ (Ex ∪ (Ed G (W \ X)).filter (· ∉ Ex)).card := card_le_card hsplit
    _ ≤ Ex.card + ((Ed G (W \ X)).filter (· ∉ Ex)).card := card_union_le _ _
    _ ≤ (1 + (C.card + D.card)) + (Ed (contr G u v) (W.erase u \ X)).card :=
        Nat.add_le_add hEx_card hinj
    _ = _ := by ring

end ThomasWollan
