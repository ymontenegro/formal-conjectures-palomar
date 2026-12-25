/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Spanning forests and the lemma of Las Vergnas

A forest on `S` is given by a parent function `p`, whose fixed points are the roots, and a rank `h`
that strictly decreases from a vertex to its parent. The reduction allows arbitrary roots: a root
may become a child, and no new root appears.
-/

@[expose] public section

namespace Thomasse
open Relation Finset

variable {V : Type*} [DecidableEq V]

/-- `v` is reachable from `u` by a directed path inside `A`. -/
def Rch (D : Digraph V) (A : Finset V) : V → V → Prop :=
  ReflTransGen fun a b => D.Adj a b ∧ a ∈ A ∧ b ∈ A

/-- `p` and `h` describe a forest on `S` with arcs of `D`. -/
structure IsForest (D : Digraph V) (S : Finset V) (p : V → V) (h : V → ℕ) : Prop where
  mem : ∀ v ∈ S, p v ∈ S
  step : ∀ v ∈ S, p v ≠ v → D.Adj (p v) v ∧ h (p v) < h v

/-- Vertices of `S` without children other than themselves. An isolated root is also a leaf. -/
def leaves (S : Finset V) (p : V → V) : Finset V := {v ∈ S | ∀ w ∈ S, p w = v → w = v}

/-- The roots of a forest on `S`. -/
def roots (S : Finset V) (p : V → V) : Finset V := {v ∈ S | p v = v}

variable {D : Digraph V} {S : Finset V} {p : V → V} {h : V → ℕ}

lemma mem_leaves {v : V} : v ∈ leaves S p ↔ v ∈ S ∧ ∀ w ∈ S, p w = v → w = v := by
  simp [leaves]

lemma mem_roots {v : V} : v ∈ roots S p ↔ v ∈ S ∧ p v = v := by simp [roots]

lemma IsForest.erase (F : IsForest D S p h) {y : V} (hy : y ∈ leaves S p) :
    IsForest D (S.erase y) p h where
  mem v hv := by
    rw [mem_erase] at hv ⊢
    exact ⟨fun e => hv.1 ((mem_leaves.1 hy).2 v hv.2 e), F.mem v hv.2⟩
  step v hv := F.step v (mem_of_mem_erase hv)

lemma IsForest.attach (F : IsForest D S p h) {y z : V} (hy : y ∉ S) (hz : z ∈ S)
    (hzy : D.Adj z y) :
    IsForest D (insert y S) (Function.update p y z) (Function.update h y (h z + 1)) where
  mem v hv := by
    rcases eq_or_ne v y with rfl | hvy
    · simp [hz]
    · have hvS := (mem_insert.1 hv).resolve_left hvy
      simp [hvy, F.mem v hvS]
  step v hv := by
    have hzy' : z ≠ y := ne_of_mem_of_not_mem hz hy
    rcases eq_or_ne v y with rfl | hvy
    · simp [hzy', hzy]
    · have hvS := (mem_insert.1 hv).resolve_left hvy
      have : p v ≠ y := ne_of_mem_of_not_mem (F.mem v hvS) hy
      simpa [hvy, this] using F.step v hvS

lemma mem_leaves_attach (F : IsForest D S p h) {y z v : V} (hy : y ∉ S) (hz : z ∈ S) :
    v ∈ leaves (insert y S) (Function.update p y z) ↔ v = y ∨ (v ≠ z ∧ v ∈ leaves S p) := by
  have hzy : z ≠ y := ne_of_mem_of_not_mem hz hy
  have key : ∀ w ∈ S, Function.update p y z w = p w := fun w hw =>
    Function.update_of_ne (ne_of_mem_of_not_mem hw hy) _ _
  rw [mem_leaves, mem_leaves]
  constructor
  · rintro ⟨hv, hl⟩
    rcases eq_or_ne v y with rfl | hvy
    · exact Or.inl rfl
    · have hvS := (mem_insert.1 hv).resolve_left hvy
      refine Or.inr ⟨?_, hvS, fun w hw e => hl w (mem_insert_of_mem hw) ((key w hw).trans e)⟩
      rintro rfl
      exact hvy (hl y (mem_insert_self _ _) (by simp)).symm
  · rintro (rfl | ⟨hvz, hvS, hl⟩)
    · refine ⟨mem_insert_self _ _, fun w hw e => ?_⟩
      rcases mem_insert.1 hw with rfl | hw
      · rfl
      · rw [key w hw] at e
        exact absurd (e ▸ F.mem w hw) hy
    · refine ⟨mem_insert_of_mem hvS, fun w hw e => ?_⟩
      rcases mem_insert.1 hw with rfl | hw
      · simp at e; exact absurd e.symm hvz
      · rw [key w hw] at e
        exact hl w hw e

lemma roots_attach {y z : V} (hy : y ∉ S) (hz : z ∈ S) :
    roots (insert y S) (Function.update p y z) ⊆ roots S p := by
  have hzy : z ≠ y := ne_of_mem_of_not_mem hz hy
  intro v hv
  rw [mem_roots] at hv ⊢
  rcases eq_or_ne v y with rfl | hvy
  · simp [hzy] at hv
  · exact ⟨(mem_insert.1 hv.1).resolve_left hvy, by simpa [hvy] using hv.2⟩

/-- The reduction of Las Vergnas: a forest with more leaves than the stability number can be changed
so that its set of leaves shrinks and no new root appears. -/
theorem reduction (D : Digraph V) (a : ℕ)
    (hst : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ D.Adj u v) → T.card ≤ a) :
    ∀ (n : ℕ) (S : Finset V) (p : V → V) (h : V → ℕ), S.card = n → IsForest D S p h →
      a < (leaves S p).card →
      ∃ p' h', IsForest D S p' h' ∧ roots S p' ⊆ roots S p ∧ leaves S p' ⊂ leaves S p := by
  intro n
  induction n with
  | zero =>
    intro S p h hS _ hl
    rw [card_eq_zero] at hS
    subst hS
    simp [leaves] at hl
  | succ n ih =>
    intro S p h hS F hl
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ : ∃ x ∈ leaves S p, ∃ y ∈ leaves S p, x ≠ y ∧ D.Adj x y := by
      by_contra hcon
      push Not at hcon
      exact absurd (hst _ hcon) (not_le.2 hl)
    have hyS := (mem_leaves.1 hy).1
    have hxS := (mem_leaves.1 hx).1
    have hins : insert y (S.erase y) = S := insert_erase hyS
    have hy0 : y ∉ S.erase y := notMem_erase _ _
    have hx0 : x ∈ S.erase y := mem_erase.2 ⟨hxy, hxS⟩
    have F0 := F.erase hy
    have hr0 : roots (S.erase y) p ⊆ roots S p := fun v hv => by
      rw [mem_roots] at hv ⊢
      exact ⟨mem_of_mem_erase hv.1, hv.2⟩
    -- after deleting `y`, only its parent can become a leaf
    have hl0 : ∀ v ∈ leaves (S.erase y) p, v ∈ leaves S p ∨ (v = p y ∧ p y ≠ y) := by
      intro v hv
      rw [mem_leaves] at hv
      by_cases e : p y = v
      · exact Or.inr ⟨e.symm, fun e' => (mem_erase.1 hv.1).1 (e.symm.trans e')⟩
      · refine Or.inl (mem_leaves.2 ⟨mem_of_mem_erase hv.1, fun w hw hwv => ?_⟩)
        exact hv.2 w (mem_erase.2 ⟨fun e' => e (e' ▸ hwv), hw⟩) hwv
    by_cases hA : p y ≠ y ∧ p y ∈ leaves (S.erase y) p
    · obtain ⟨hqy, hq⟩ := hA
      have hqL : p y ∉ leaves S p := fun hh =>
        hqy ((mem_leaves.1 hh).2 y hyS rfl).symm
      have hcard : a < (leaves (S.erase y) p).card := by
        have hsub : insert (p y) ((leaves S p).erase y) ⊆ leaves (S.erase y) p := by
          intro v hv
          rcases mem_insert.1 hv with rfl | hv
          · exact hq
          · obtain ⟨hvy, hv⟩ := mem_erase.1 hv
            rw [mem_leaves] at hv ⊢
            exact ⟨mem_erase.2 ⟨hvy, hv.1⟩, fun w hw => hv.2 w (mem_of_mem_erase hw)⟩
        have := card_le_card hsub
        rw [card_insert_of_notMem (fun hh => hqL (mem_of_mem_erase hh)),
          card_erase_add_one hy] at this
        omega
      obtain ⟨p', h', F', hr', hl'⟩ := ih (S.erase y) p h
        (by rw [card_erase_of_mem hyS, hS]; rfl) F0 hcard
      have hq0 := (mem_leaves.1 hq).1
      -- it suffices to attach `y` to a suitable `z`
      have fin : ∀ z ∈ S.erase y, D.Adj z y → (p y ∈ leaves (S.erase y) p' → z = p y) →
          (∃ w ∈ leaves S p, w ≠ y ∧ (w = z ∨ w ∉ leaves (S.erase y) p')) →
          ∃ p' h', IsForest D S p' h' ∧ roots S p' ⊆ roots S p ∧ leaves S p' ⊂ leaves S p := by
        intro z hz hzy hzq ⟨w, hwL, hwy, hw⟩
        refine ⟨_, _, hins ▸ F'.attach hy0 hz hzy, ?_, ?_⟩
        · have := roots_attach (p := p') hy0 hz
          rw [hins] at this
          exact this.trans (hr'.trans hr0)
        · have hm := fun v => mem_leaves_attach (v := v) F' hy0 hz
          rw [hins] at hm
          rw [ssubset_iff_of_subset]
          · refine ⟨w, hwL, fun hh => ?_⟩
            rcases (hm w).1 hh with e | ⟨e1, e2⟩
            · exact hwy e
            · exact hw.elim e1 (fun h => h e2)
          · intro v hv
            rcases (hm v).1 hv with rfl | ⟨e1, e2⟩
            · exact hy
            · rcases hl0 v (hl'.1 e2) with h1 | ⟨rfl, -⟩
              · exact h1
              · exact absurd (hzq e2).symm e1
      by_cases hq' : p y ∈ leaves (S.erase y) p'
      · obtain ⟨w, hw, hw'⟩ := exists_of_ssubset hl'
        refine fin _ hq0 (F.step y hyS hqy).1 (fun _ => rfl) ⟨w, ?_, ?_, Or.inr hw'⟩
        · rcases hl0 w hw with h1 | ⟨rfl, -⟩
          · exact h1
          · exact absurd hq' hw'
        · exact (mem_erase.1 (mem_leaves.1 hw).1).1
      · exact fin x hx0 hadj (fun hh => absurd hh hq') ⟨x, hx, hxy, Or.inl rfl⟩
    · have hm := fun v => mem_leaves_attach (v := v) F0 hy0 hx0
      rw [hins] at hm
      refine ⟨_, _, hins ▸ F0.attach hy0 hx0 hadj, ?_, ?_⟩
      · have := roots_attach (p := p) hy0 hx0
        rw [hins] at this
        exact this.trans hr0
      · rw [ssubset_iff_of_subset]
        · refine ⟨x, hx, fun hh => ?_⟩
          rcases (hm x).1 hh with e | ⟨e, -⟩
          · exact hxy e
          · exact e rfl
        · intro v hv
          rcases (hm v).1 hv with rfl | ⟨-, e2⟩
          · exact hy
          · rcases hl0 v e2 with h1 | ⟨rfl, h2⟩
            · exact h1
            · exact absurd ⟨h2, e2⟩ hA

/-- Every forest can be reduced to one with at most `a` leaves and no new roots. -/
theorem lasVergnas_reduce (D : Digraph V) (a : ℕ)
    (hst : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ D.Adj u v) → T.card ≤ a)
    (S : Finset V) (p : V → V) (h : V → ℕ) (F : IsForest D S p h) :
    ∃ p' h', IsForest D S p' h' ∧ roots S p' ⊆ roots S p ∧ (leaves S p').card ≤ a := by
  induction hn : (leaves S p).card using Nat.strong_induction_on generalizing p h with
  | _ n ih =>
    by_cases hle : (leaves S p).card ≤ a
    · exact ⟨p, h, F, Subset.rfl, hle⟩
    · obtain ⟨p', h', F', hr, hl⟩ := reduction D a hst _ S p h rfl F (not_le.1 hle)
      obtain ⟨p'', h'', F'', hr', hl'⟩ := ih _ (hn ▸ card_lt_card hl) p' h' F' rfl
      exact ⟨p'', h'', F'', hr'.trans hr, hl'⟩

/-- If all of `S` is reachable from `R` inside `S`, there is a forest on `S` with roots in `R`. -/
theorem exists_forest (D : Digraph V) (S R : Finset V) (hRS : R ⊆ S)
    (hdom : ∀ v ∈ S, ∃ r ∈ R, Rch D S r v) :
    ∃ p h, IsForest D S p h ∧ roots S p ⊆ R := by
  suffices H : ∀ (n : ℕ) (T : Finset V) (p : V → V) (h : V → ℕ), (S \ T).card = n → R ⊆ T → T ⊆ S →
      IsForest D T p h → roots T p ⊆ R → ∃ p h, IsForest D S p h ∧ roots S p ⊆ R from
    H _ R id (fun _ => 0) rfl Subset.rfl hRS ⟨fun v hv => hv, fun v _ hv => absurd rfl hv⟩
      (fun v hv => (mem_roots.1 hv).1)
  intro n
  induction n with
  | zero =>
    intro T p h hn hRT hTS F hr
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    obtain rfl := Subset.antisymm hTS hn
    exact ⟨p, h, F, hr⟩
  | succ n ih =>
    intro T p h hn hRT hTS F hr
    obtain ⟨v, hv⟩ : (S \ T).Nonempty := card_pos.1 (by omega)
    obtain ⟨hvS, hvT⟩ := mem_sdiff.1 hv
    obtain ⟨r, hr', hrv⟩ := hdom v hvS
    have cross : ∀ v, Rch D S r v → v ∉ T → ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ D.Adj a b := by
      intro v hv
      induction hv with
      | refl => exact fun hh => absurd (hRT hr') hh
      | @tail b c _ hbc ih' =>
        intro hc
        by_cases hb : b ∈ T
        · exact ⟨b, hb, c, hbc.2.2, hc, hbc.1⟩
        · exact ih' hb
    obtain ⟨a, haT, b, hbS, hbT, hab⟩ := cross v hrv hvT
    refine ih (insert b T) _ _ ?_ (hRT.trans (subset_insert _ _)) (insert_subset hbS hTS)
      (F.attach hbT haT hab) ((roots_attach hbT haT).trans hr)
    have : S \ insert b T = (S \ T).erase b := by ext; simp; tauto
    rw [this, card_erase_of_mem (mem_sdiff.2 ⟨hbS, hbT⟩), hn]; rfl

/-- Every vertex of a forest is reachable from a root. -/
lemma IsForest.exists_root (F : IsForest D S p h) (v : V) (hv : v ∈ S) :
    ∃ r ∈ roots S p, Rch D S r v := by
  induction hn : h v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases e : p v = v
    · exact ⟨v, mem_roots.2 ⟨hv, e⟩, ReflTransGen.refl⟩
    · obtain ⟨hadj, hlt⟩ := F.step v hv e
      obtain ⟨r, hr, hrv⟩ := ih _ (hn ▸ hlt) (p v) (F.mem v hv) rfl
      exact ⟨r, hr, hrv.tail ⟨hadj, F.mem v hv, hv⟩⟩

end Thomasse
