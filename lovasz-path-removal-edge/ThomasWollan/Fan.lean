/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MengerHamilton.Menger
public import ThomasWollan.Linkage

/-!
# Fans, Menger's theorem and rigid separations

* `linkedL_of_fan` (P2): disjoint paths from every `y ∈ Y` into a region `Q`, meeting `Y` only at
  their start and `Q` only at their end, together with a linked target `(G[Q], Z)` containing the
  ends, give a linkage of `(G, Y)`.
* `fan_or_sep` (P3): Menger's theorem (registered entry PALOMAR-2026-10-15-000020) in the form
  "either a fan from `Y` to `Z`, or a separator `X'` with `|X'| < |Y|` and a fan from `X'` to `Z`".
* `fan_or_rigid`: given a separation `(A, B)` with `Y ⊆ A` whose side `B` is linked on small subsets
  of `A ∩ B`, either `(G, Y)` is linked or there is a separation `(A', B')` with `Y ⊆ A' ⊆ A`,
  `B ⊆ B'`, `|A' ∩ B'| < |Y|` and `(G[B'], A' ∩ B')` linked. This is the argument used in the
  proof of Theorem 1.1 and of Claim 2.2 of Thomas–Wollan.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*}

theorem IsPathL.mem_of_rs' {G : SimpleGraph V} {B : Finset V} {a b : V} {l : List V}
    (h : IsPathL (rs G B) a b l) (hb : b ∈ B) : ∀ x ∈ l, x ∈ B := by
  intro x hx
  exact h.reverse.mem_of_rs hb x (List.mem_reverse.2 hx)

theorem walk_mem_of_rs {G : SimpleGraph V} {B : Finset V} {a b : V} (p : (rs G B).Walk a b)
    (ha : a ∈ B) : ∀ x ∈ p.support, x ∈ B := by
  induction p with
  | nil => simpa using ha
  | cons h p ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih h.2.2 x hx

theorem rs_rs_of_subset' (G : SimpleGraph V) {B C : Finset V} (h : B ⊆ C) :
    rs (rs G C) B = rs G B := by
  ext x y
  simp only [rs_adj]
  constructor
  · rintro ⟨⟨h1, -, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h h2, h h3⟩, h2, h3⟩

/-- **Fan lemma (P2).** -/
theorem linkedL_of_fan {G : SimpleGraph V} {Y Q Zt : Finset V} {z : V → V} {F : V → List V}
    (hF : ∀ y ∈ Y, IsPathL G y (z y) (F y)) (hz : ∀ y ∈ Y, z y ∈ Zt) (hZt : Zt ⊆ Q)
    (hQ : ∀ y ∈ Y, ∀ x ∈ F y, x ∈ Q → x = z y) (hYF : ∀ y ∈ Y, ∀ x ∈ F y, x ∈ Y → x = y)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∀ x ∈ F y, x ∉ F y') (hT : LinkedL (rs G Q) Zt) :
    LinkedL G Y := by
  intro n I s t hXI hD
  have hzinj : ∀ y ∈ Y, ∀ y' ∈ Y, z y = z y' → y = y' := by
    intro y hy y' hy' h
    by_contra hne
    exact hd y hy y' hy' hne (z y) (hF y hy).last_mem (h ▸ (hF y' hy').last_mem)
  have hD' : Dist I (fun i => z (s i)) (fun i => z (t i)) := by
    intro i hi j hj
    refine ⟨fun h => (hD i hi j hj).1 (hzinj _ (hXI i hi).1 _ (hXI j hj).2 h), fun hij => ?_⟩
    exact ⟨fun h => ((hD i hi j hj).2 hij).1 (hzinj _ (hXI i hi).1 _ (hXI j hj).1 h),
      fun h => ((hD i hi j hj).2 hij).2 (hzinj _ (hXI i hi).2 _ (hXI j hj).2 h)⟩
  obtain ⟨R, hR⟩ := hT n I _ _ (fun i hi => ⟨hz _ (hXI i hi).1, hz _ (hXI i hi).2⟩) hD'
  have hRQ : ∀ i ∈ I, ∀ x ∈ R i, x ∈ Q := fun i hi =>
    (hR.path i hi).mem_of_rs (hZt (hz _ (hXI i hi).1))
  -- the glued paths
  have hmid : ∀ i ∈ I, IsPathL G (z (s i)) (t i) ((R i).dropLast ++ (F (t i)).reverse) := by
    intro i hi
    refine IsPathL.glue ((hR.path i hi).mono (rs_le G Q)) (hF _ (hXI i hi).2).reverse ?_
    intro x hx hx'
    exact hQ _ (hXI i hi).2 x (List.mem_reverse.1 hx') (hRQ i hi x hx)
  have hfull : ∀ i ∈ I, IsPathL G (s i) (t i)
      ((F (s i)).dropLast ++ ((R i).dropLast ++ (F (t i)).reverse)) := by
    intro i hi
    refine IsPathL.glue (hF _ (hXI i hi).1) (hmid i hi) ?_
    intro x hx hx'
    rcases mem_of_mem_dropLast_append hx' with h | h
    · exact hQ _ (hXI i hi).1 x hx (hRQ i hi x h)
    · exact absurd (List.mem_reverse.1 h)
        (hd _ (hXI i hi).1 _ (hXI i hi).2 (hD i hi i hi).1 x hx)
  -- vertices of `Y ∩ Q` are ends of their own fan path, hence in `Zt`
  have hYQ : ∀ x ∈ Y, x ∈ Q → x = z x := fun x hx hxQ => hQ x hx x (hF x hx).head_mem hxQ
  refine ⟨fun i => (F (s i)).dropLast ++ ((R i).dropLast ++ (F (t i)).reverse),
    hfull, ?_, ?_⟩
  · intro i hi x hx hxY
    rcases mem_of_mem_dropLast_append hx with h | h
    · exact Or.inl (hYF _ (hXI i hi).1 x h hxY)
    rcases mem_of_mem_dropLast_append h with h | h
    · have hxQ := hRQ i hi x h
      have hxz := hYQ x hxY hxQ
      have hxZt : x ∈ Zt := hxz ▸ hz x hxY
      rcases hR.avoid i hi x h hxZt with h' | h'
      · left
        exact hzinj _ hxY _ (hXI i hi).1 (hxz.symm.trans h')
      · right
        exact hzinj _ hxY _ (hXI i hi).2 (hxz.symm.trans h')
    · exact Or.inr (hYF _ (hXI i hi).2 x (List.mem_reverse.1 h) hxY)
  · intro i hi j hj hij x hx hx'
    have hsi := (hXI i hi).1
    have hti := (hXI i hi).2
    have hsj := (hXI j hj).1
    have htj := (hXI j hj).2
    have d1 := hD i hi j hj
    have d2 := hD j hj i hi
    have hne1 : s i ≠ s j := (d1.2 hij).1
    have hne2 : t i ≠ t j := (d1.2 hij).2
    -- a vertex of `R i` in some fan path is in `Zt`
    have key : ∀ a ∈ I, ∀ y ∈ Y, ∀ w ∈ R a, w ∈ F y → z y = z (s a) ∨ z y = z (t a) := by
      intro a ha y hy w hwR hwF
      have hwz := hQ y hy w hwF (hRQ a ha w hwR)
      subst hwz
      exact hR.avoid a ha _ hwR (hz y hy)
    rcases mem_of_mem_dropLast_append hx with h1 | h1 <;>
    [skip; rcases mem_of_mem_dropLast_append h1 with h1 | h1] <;>
    rcases mem_of_mem_dropLast_append hx' with h2 | h2 <;>
    (try rcases mem_of_mem_dropLast_append h2 with h2 | h2) <;>
    (try rw [List.mem_reverse] at h1) <;> (try rw [List.mem_reverse] at h2)
    · exact hd _ hsi _ hsj hne1 x h1 h2
    · rcases key j hj _ hsi x h2 h1 with h | h
      · exact hne1 (hzinj _ hsi _ hsj h)
      · exact d1.1 (hzinj _ hsi _ htj h)
    · exact hd _ hsi _ htj d1.1 x h1 h2
    · rcases key i hi _ hsj x h1 h2 with h | h
      · exact hne1 (hzinj _ hsj _ hsi h).symm
      · exact d2.1 (hzinj _ hsj _ hti h)
    · exact hR.disj i hi j hj hij x h1 h2
    · rcases key i hi _ htj x h1 h2 with h | h
      · exact d1.1 (hzinj _ htj _ hsi h).symm
      · exact hne2 (hzinj _ htj _ hti h).symm
    · exact hd _ hti _ hsj d2.1.symm x h1 h2
    · rcases key j hj _ hti x h2 h1 with h | h
      · exact d2.1 (hzinj _ hti _ hsj h).symm
      · exact hne2 (hzinj _ hti _ htj h)
    · exact hd _ hti _ htj hne2 x h1 h2

variable [Fintype V] [DecidableEq V]

open Classical

/-- `F` is a fan from `Y` to `Z`: for each `y ∈ Y` a path `F y` from `y` to `z y ∈ Z`, meeting `Z`
only at its end and `Y` only at its start; the paths are pairwise disjoint. -/
def IsFan (G : SimpleGraph V) (Y Z : Finset V) (z : V → V) (F : V → List V) : Prop :=
  ∀ y ∈ Y, IsPathL G y (z y) (F y) ∧ z y ∈ Z ∧ (∀ x ∈ F y, x ∈ Z → x = z y) ∧
    (∀ x ∈ F y, x ∈ Y → x = y) ∧ ∀ y' ∈ Y, y ≠ y' → ∀ x ∈ F y, x ∉ F y'

/-- A path from `Y` to `Z` contains a path from `Y` to `Z` meeting `Y` only at its start and `Z`
only at its end. -/
theorem normalize {G : SimpleGraph V} {Y Z : Finset V} {a b : V} {l : List V}
    (h : IsPathL G a b l) (ha : a ∈ Y) (hb : b ∈ Z) :
    ∃ a' b' l', IsPathL G a' b' l' ∧ a' ∈ Y ∧ b' ∈ Z ∧ (∀ x ∈ l', x ∈ Y → x = a') ∧
      (∀ x ∈ l', x ∈ Z → x = b') ∧ ∀ x ∈ l', x ∈ l := by
  obtain ⟨l₁, c, l₂, e, hc, h1⟩ := exists_first (· ∈ Z) l ⟨b, h.last_mem, hb⟩
  rw [e] at h
  have hac := h.split.1
  obtain ⟨m₁, d, m₂, e', hd, h2⟩ := exists_last (· ∈ Y) (l₁ ++ [c]) ⟨a, hac.head_mem, ha⟩
  rw [e'] at hac
  have hdc := hac.split.2
  have hsub : ∀ x ∈ d :: m₂, x ∈ l₁ ++ [c] := by
    intro x hx
    rw [e']
    exact List.mem_append_right _ hx
  refine ⟨d, c, d :: m₂, hdc, hd, hc, ?_, ?_, ?_⟩
  · intro x hx hxY
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact absurd hxY (h2 x hx)
  · intro x hx hxZ
    rcases List.mem_append.1 (hsub x hx) with hx1 | hx1
    · exact absurd hxZ (h1 x hx1)
    · simpa using hx1
  · intro x hx
    rw [e]
    rcases List.mem_append.1 (hsub x hx) with hx1 | hx1
    · exact List.mem_append_left _ hx1
    · simp at hx1
      subst hx1
      simp

/-- **Menger alternative (P3).** -/
theorem fan_or_sep (G : SimpleGraph V) (Y Z : Finset V) :
    (∃ z F, IsFan G Y Z z F) ∨
    ∃ X' : Finset V, X'.card < Y.card ∧ Menger.Separates G Y Z X' ∧ ∃ z F, IsFan G X' Z z F := by
  obtain ⟨X, hsep, a, b, p, hp, hd⟩ := Menger.exists_separator_and_paths G Y Z
  have hn : ∀ i, ∃ a' b' l', IsPathL G a' b' l' ∧ a' ∈ Y ∧ b' ∈ Z ∧
      (∀ x ∈ l', x ∈ Y → x = a') ∧ (∀ x ∈ l', x ∈ Z → x = b') ∧ ∀ x ∈ l', x ∈ (p i).support :=
    fun i => normalize (IsPathL.ofWalk _ (hp i).2.2) (hp i).1 (hp i).2.1
  choose a' b' L hL ha' hb' hLY hLZ hLsub using hn
  by_cases h0 : X.card = 0
  · have hX0 : X = ∅ := card_eq_zero.1 h0
    by_cases hcard : Y.card ≤ X.card
    · left
      have hY0 : Y = ∅ := card_eq_zero.1 (by omega)
      exact ⟨id, fun _ => [], fun y hy => by rw [hY0] at hy; simp at hy⟩
    · right
      refine ⟨X, by omega, hsep, id, fun _ => [], fun y hy => ?_⟩
      rw [hX0] at hy
      simp at hy
  haveI : Nonempty (Fin X.card) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
  have hLd : ∀ i j, i ≠ j → ∀ x ∈ L i, x ∉ L j := fun i j hij x hx hx' =>
    hd i j hij x (hLsub i x hx) (hLsub j x hx')
  by_cases hcard : Y.card ≤ X.card
  · left
    have hinj : Function.Injective a' := fun i j hij => by
      by_contra hne
      exact hLd i j hne (a' i) (hL i).head_mem (hij ▸ (hL j).head_mem)
    have himg : univ.image a' = Y := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rw [mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact ha' i
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        exact hcard
    have hex : ∀ y ∈ Y, ∃ i, a' i = y := fun y hy => by
      rw [← himg, mem_image] at hy
      obtain ⟨i, -, hi⟩ := hy
      exact ⟨i, hi⟩
    choose! ι hι using hex
    refine ⟨fun y => b' (ι y), fun y => L (ι y), fun y hy => ⟨?_, hb' _, hLZ _, ?_, ?_⟩⟩
    · have := hL (ι y)
      rwa [hι y hy] at this
    · intro x hx hxY
      rw [← hι y hy]
      exact hLY _ x hx hxY
    · intro y' hy' hne x hx hx'
      have hij : ι y ≠ ι y' := fun h => hne (by rw [← hι y hy, ← hι y' hy', h])
      exact hLd _ _ hij x hx hx'
  · right
    push_neg at hcard
    refine ⟨X, hcard, hsep, ?_⟩
    have hmeet : ∀ i, ∃ c ∈ X, c ∈ L i := fun i => by
      obtain ⟨w, -, hw⟩ := (hL i).toWalk
      obtain ⟨c, hcX, hc⟩ := hsep _ (ha' i) _ (hb' i) w
      exact ⟨c, hcX, hw ▸ hc⟩
    choose c hcX hcL using hmeet
    have hcinj : Function.Injective c := fun i j hij => by
      by_contra hne
      exact hLd i j hne (c i) (hcL i) (hij ▸ hcL j)
    have himg : univ.image c = X := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rw [mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact hcX i
      · rw [card_image_of_injective _ hcinj, card_univ, Fintype.card_fin]
    have hex : ∀ x ∈ X, ∃ i, c i = x := fun x hx => by
      rw [← himg, mem_image] at hx
      obtain ⟨i, -, hi⟩ := hx
      exact ⟨i, hi⟩
    choose! ι hι using hex
    have htail : ∀ i, ∃ u₂, IsPathL G (c i) (b' i) (c i :: u₂) ∧ ∀ x ∈ c i :: u₂, x ∈ L i := by
      intro i
      obtain ⟨u₁, u₂, e⟩ := List.append_of_mem (hcL i)
      have h' := hL i
      rw [e] at h'
      exact ⟨u₂, h'.split.2, fun x hx => by rw [e]; exact List.mem_append_right _ hx⟩
    choose u hu husub using htail
    refine ⟨fun x => b' (ι x), fun x => c (ι x) :: u (ι x), fun x hx => ⟨?_, hb' _, ?_, ?_, ?_⟩⟩
    · show IsPathL G x (b' (ι x)) (c (ι x) :: u (ι x))
      have h := hu (ι x)
      rw [hι x hx] at h ⊢
      exact h
    · intro w hw hwZ
      exact hLZ _ w (husub _ w hw) hwZ
    · intro w hw hwX
      have hw' : w ∈ univ.image c := by rw [himg]; exact hwX
      rw [mem_image] at hw'
      obtain ⟨j, -, hj⟩ := hw'
      have hji : j = ι x := by
        by_contra hne
        exact hLd j (ι x) hne w (hj ▸ hcL j) (husub _ w hw)
      rw [← hι x hx, ← hj, hji]
    · intro x' hx' hne w hw hw'
      have hij : ι x ≠ ι x' := fun h => hne (by rw [← hι x hx, ← hι x' hx', h])
      exact hLd _ _ hij w (husub _ w hw) (husub _ w hw')


theorem walk_avoid_of_tail {H : SimpleGraph V} {X' : Finset V} {x b : V} {l : List V}
    (hl : IsPathL H x b l) (hX' : ∀ w ∈ l, w ∈ X' → w = x) {w : V} (hw : w ∈ l) (hwx : w ≠ x) :
    ∃ p : H.Walk b w, ∀ y ∈ p.support, y ∉ X' := by
  obtain ⟨v₁, v₂, e⟩ := List.append_of_mem hw
  rw [e] at hl hX'
  have hsplit := hl.split.2
  obtain ⟨p, -, hp⟩ := hsplit.reverse.toWalk
  refine ⟨p, fun y hy hyX => ?_⟩
  rw [hp, List.mem_reverse] at hy
  have hyx := hX' y (List.mem_append_right _ hy) hyX
  subst hyx
  -- `y` is the head of the whole path, which lies in `v₁` (since `w ≠ y`)
  have hhead := hl.head
  cases v₁ with
  | nil =>
    simp at hhead
    exact hwx hhead
  | cons a r =>
    simp at hhead
    subst hhead
    have hnd := hl.nodup
    rw [List.nodup_append] at hnd
    exact hnd.2.2 a (List.mem_cons_self) a hy rfl

/-- **Fan or rigid separation.** Let `(A, B)` separate the edges of `G`, `Y ⊆ A`, and suppose
`(G[B], Z)` is linked for every `Z ⊆ A ∩ B` with `|Z| ≤ |Y|`. Then `(G, Y)` is linked, or there is
a separation `(A', B')` with `A' ∪ B' = A ∪ B`, `Y ⊆ A' ⊆ A`, `B ⊆ B'`, `|A' ∩ B'| < |Y|` and
`(G[B'], A' ∩ B')` linked. -/
theorem fan_or_rigid {G : SimpleGraph V} {A B Y : Finset V}
    (hsep : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) (hY : Y ⊆ A)
    (hT : ∀ Zt ⊆ A ∩ B, Zt.card ≤ Y.card → LinkedL (rs G B) Zt) :
    LinkedL G Y ∨ ∃ A' B', (∀ u v, G.Adj u v → (u ∈ A' ∧ v ∈ A') ∨ (u ∈ B' ∧ v ∈ B')) ∧
      A' ∪ B' = A ∪ B ∧ Y ⊆ A' ∧ A' ⊆ A ∧ B ⊆ B' ∧ (A' ∩ B').card < Y.card ∧
      LinkedL (rs G B') (A' ∩ B') := by
  set S := A ∩ B with hS
  set H := rs G A with hH
  rcases fan_or_sep H Y S with ⟨z, F, hF⟩ | ⟨X', hX'c, hX'sep, z, F, hF⟩
  · left
    have hFA : ∀ y ∈ Y, ∀ x ∈ F y, x ∈ A := fun y hy => (hF y hy).1.mem_of_rs (hY hy)
    refine linkedL_of_fan (Q := B) (Zt := Y.image z) (z := z) (F := F)
      (fun y hy => (hF y hy).1.mono (rs_le G A)) (fun y hy => mem_image_of_mem z hy) ?_ ?_
      (fun y hy => (hF y hy).2.2.2.1) (fun y hy => (hF y hy).2.2.2.2) ?_
    · intro w hw
      rw [mem_image] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact (mem_inter.1 (hF y hy).2.1).2
    · intro y hy x hx hxB
      exact (hF y hy).2.2.1 x hx (mem_inter.2 ⟨hFA y hy x hx, hxB⟩)
    · refine hT _ ?_ card_image_le
      intro w hw
      rw [mem_image] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact (hF y hy).2.1
  · right
    have hX'A : X' ⊆ A := by
      intro x hx
      exact (hF x hx).1.mem_of_rs' (mem_inter.1 (hF x hx).2.1).1 x (hF x hx).1.head_mem
    let R : Finset V := univ.filter fun v => ∃ s ∈ S, ∃ p : H.Walk s v, ∀ x ∈ p.support, x ∉ X'
    have hR1 : ∀ u v, H.Adj u v → u ∈ R → v ∉ X' → v ∈ R := by
      intro u v huv hu hv
      simp only [R, mem_filter, mem_univ, true_and] at hu ⊢
      obtain ⟨s, hs, p, hp⟩ := hu
      refine ⟨s, hs, p.concat huv, fun x hx => ?_⟩
      rw [Walk.support_concat] at hx
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hp x hx
      · rw [hx]; exact hv
    have hRX : ∀ v ∈ R, v ∉ X' := by
      intro v hv
      simp only [R, mem_filter, mem_univ, true_and] at hv
      obtain ⟨s, -, p, hp⟩ := hv
      exact hp v p.end_mem_support
    have hR2 : ∀ y ∈ Y, y ∉ R := by
      intro y hy hyR
      simp only [R, mem_filter, mem_univ, true_and] at hyR
      obtain ⟨s, hs, p, hp⟩ := hyR
      obtain ⟨x, hx, hxp⟩ := hX'sep y hy s hs p.reverse
      rw [Walk.support_reverse, List.mem_reverse] at hxp
      exact hp x hxp hx
    have hR3 : ∀ s ∈ S, s ∉ X' → s ∈ R := by
      intro s hs hsX
      simp only [R, mem_filter, mem_univ, true_and]
      exact ⟨s, hs, Walk.nil, by simpa using hsX⟩
    have hRA : R ⊆ A := by
      intro v hv
      simp only [R, mem_filter, mem_univ, true_and] at hv
      obtain ⟨s, hs, p, -⟩ := hv
      exact walk_mem_of_rs p (mem_inter.1 hs).1 v p.end_mem_support
    have hFR : ∀ x ∈ X', ∀ w ∈ F x, w ≠ x → w ∈ R := by
      intro x hx w hw hwx
      obtain ⟨p, hp⟩ := walk_avoid_of_tail (hF x hx).1 (hF x hx).2.2.2.1 hw hwx
      simp only [R, mem_filter, mem_univ, true_and]
      exact ⟨z x, (hF x hx).2.1, p, hp⟩
    set A' := A \ R
    set B' := X' ∪ R ∪ B
    have hint : A' ∩ B' = X' := by
      ext x
      simp only [A', B', mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨⟨hxA, hxR⟩, (hxX | hxR') | hxB⟩
        · exact hxX
        · exact absurd hxR' hxR
        · by_contra hxX
          exact hxR (hR3 x (mem_inter.2 ⟨hxA, hxB⟩) hxX)
      · intro hx
        exact ⟨⟨hX'A hx, fun h => hRX x h hx⟩, Or.inl (Or.inl hx)⟩
    refine ⟨A', B', ?_, ?_, ?_, sdiff_subset, fun x hx => mem_union_right _ hx, ?_, ?_⟩
    · intro u v huv
      rcases hsep u v huv with h | h
      · by_cases hu : u ∈ R
        · right
          refine ⟨mem_union_left _ (mem_union_right _ hu), ?_⟩
          by_cases hv : v ∈ X'
          · exact mem_union_left _ (mem_union_left _ hv)
          · exact mem_union_left _ (mem_union_right _ (hR1 u v ⟨huv, h.1, h.2⟩ hu hv))
        by_cases hv : v ∈ R
        · right
          refine ⟨?_, mem_union_left _ (mem_union_right _ hv)⟩
          by_cases hu' : u ∈ X'
          · exact mem_union_left _ (mem_union_left _ hu')
          · exact mem_union_left _ (mem_union_right _ (hR1 v u ⟨huv.symm, h.2, h.1⟩ hv hu'))
        · left
          exact ⟨mem_sdiff.2 ⟨h.1, hu⟩, mem_sdiff.2 ⟨h.2, hv⟩⟩
      · right
        exact ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩
    · ext x
      simp only [A', B', mem_union, mem_sdiff]
      constructor
      · rintro (⟨hxA, -⟩ | (hxX | hxR) | hxB)
        · exact Or.inl hxA
        · exact Or.inl (hX'A hxX)
        · exact Or.inl (hRA hxR)
        · exact Or.inr hxB
      · rintro (hxA | hxB)
        · by_cases hxR : x ∈ R
          · exact Or.inr (Or.inl (Or.inr hxR))
          · exact Or.inl ⟨hxA, hxR⟩
        · exact Or.inr (Or.inr hxB)
    · intro y hy
      exact mem_sdiff.2 ⟨hY hy, hR2 y hy⟩
    · rw [hint]
      exact hX'c
    · rw [hint]
      have hFB' : ∀ x ∈ X', ∀ w ∈ F x, w ∈ B' := by
        intro x hx w hw
        by_cases hwx : w = x
        · rw [hwx]; exact mem_union_left _ (mem_union_left _ hx)
        · exact mem_union_left _ (mem_union_right _ (hFR x hx w hw hwx))
      have hFA : ∀ x ∈ X', ∀ w ∈ F x, w ∈ A := fun x hx =>
        (hF x hx).1.mem_of_rs' (mem_inter.1 (hF x hx).2.1).1
      refine linkedL_of_fan (Q := B) (Zt := X'.image z) (z := z) (F := F) ?_
        (fun y hy => mem_image_of_mem z hy) ?_ ?_ (fun y hy => (hF y hy).2.2.2.1)
        (fun y hy => (hF y hy).2.2.2.2) ?_
      · intro x hx
        refine (hF x hx).1.imp_on fun a ha b hb hab => ⟨hab.1, hFB' x hx a ha, hFB' x hx b hb⟩
      · intro w hw
        rw [mem_image] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        exact (mem_inter.1 (hF y hy).2.1).2
      · intro y hy x hx hxB
        exact (hF y hy).2.2.1 x hx (mem_inter.2 ⟨hFA y hy x hx, hxB⟩)
      · rw [rs_rs_of_subset' G (fun x hx => mem_union_right _ hx)]
        refine hT _ ?_ (card_image_le.trans hX'c.le)
        intro w hw
        rw [mem_image] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        exact (hF y hy).2.1

end ThomasWollan
