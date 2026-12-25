/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.Forest
import Mathlib.Tactic

/-!
# Good paths

`Good D P f g`: the path `P` receives an arc from `f`, which lies in a terminal strong component of
`V \ P`, and sends an arc to `g`, which lies in a different initial strong component. These are the
good paths of Thomassé, stated through reachability.
-/

@[expose] public section

namespace Thomasse
open Relation Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}

/-- The vertices outside a list. -/
def out (P : List V) : Finset V := {v | v ∉ P}

@[simp] lemma mem_out {P : List V} {v : V} : v ∈ out P ↔ v ∉ P := by simp [out]

omit [Fintype V] [DecidableEq V] in
lemma Rch.mono {A B : Finset V} (hAB : A ⊆ B) {u v : V} (huv : Rch D A u v) : Rch D B u v :=
  ReflTransGen.mono (fun _ _ hab => ⟨hab.1, hAB hab.2.1, hAB hab.2.2⟩) _ _ huv

omit [Fintype V] [DecidableEq V] in
lemma Rch.mem {A : Finset V} {u v : V} (huv : Rch D A u v) (hu : u ∈ A) : v ∈ A := by
  induction huv with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.2

omit [Fintype V] in
/-- A path in `A` that does not start at `x` avoids `x`, or reaches `x` for a first time. -/
lemma Rch.avoid {A : Finset V} {x t v : V} (htx : t ≠ x) (htv : Rch D A t v) :
    (v ≠ x ∧ Rch D (A.erase x) t v) ∨
      ∃ w, w ∈ A.erase x ∧ Rch D (A.erase x) t w ∧ D.Adj w x ∧ Rch D A x v := by
  induction htv with
  | refl => exact Or.inl ⟨htx, ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hb, h1⟩ | ⟨w, hw, h1, h2, h3⟩
    · have hb' : b ∈ A.erase x := mem_erase.2 ⟨hb, hbc.2.1⟩
      rcases eq_or_ne c x with rfl | hc
      · exact Or.inr ⟨b, hb', h1, hbc.1, ReflTransGen.refl⟩
      · exact Or.inl ⟨hc, h1.tail ⟨hbc.1, hb', mem_erase.2 ⟨hc, hbc.2.2⟩⟩⟩
    · exact Or.inr ⟨w, hw, h1, h2, h3.tail hbc⟩

omit [Fintype V] in
/-- Dual version: the last exit from `x`. -/
lemma Rch.leave {A : Finset V} {x t v : V} (htx : t ≠ x) (hvt : Rch D A v t) :
    (v ≠ x ∧ Rch D (A.erase x) v t) ∨
      ∃ w, w ∈ A.erase x ∧ Rch D (A.erase x) w t ∧ D.Adj x w := by
  induction hvt using ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨htx, ReflTransGen.refl⟩
  | @head b c hbc _ ih =>
    rcases ih with ⟨hc, h1⟩ | h1
    · have hc' : c ∈ A.erase x := mem_erase.2 ⟨hc, hbc.2.2⟩
      rcases eq_or_ne b x with rfl | hb
      · exact Or.inr ⟨c, hc', h1, hbc.1⟩
      · exact Or.inl ⟨hb, h1.head ⟨hbc.1, mem_erase.2 ⟨hb, hbc.2.1⟩, hc'⟩⟩
    · exact Or.inr h1

omit [DecidableEq V] in
/-- In a finite preorder every element lies below an element of a terminal class. -/
lemma exists_terminal (r : V → V → Prop) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (u : V) :
    ∃ t, r u t ∧ ∀ w, r t w → r w t := by
  classical
  obtain ⟨t, ht, hmin⟩ := exists_min_image ({t | r u t} : Finset V)
    (fun t => ({w | r t w} : Finset V).card) ⟨u, by simp [hrefl]⟩
  simp only [mem_filter, mem_univ, true_and] at ht hmin
  refine ⟨t, ht, fun w hw => ?_⟩
  have hsub : ({z | r w z} : Finset V) ⊆ ({z | r t z} : Finset V) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact htrans _ _ _ hw hz
  have := eq_of_subset_of_card_le hsub (hmin w (htrans _ _ _ ht hw))
  have ht' : t ∈ ({z | r t z} : Finset V) := by simp [hrefl]
  rw [← this] at ht'
  simpa using ht'

/-- `P` is a good path with in-neighbour `f` and out-neighbour `g`. -/
structure Good (D : Digraph V) (P : List V) (f g : V) : Prop where
  ne : P ≠ []
  chain : P.IsChain D.Adj
  nodup : P.Nodup
  hf : f ∉ P
  hg : g ∉ P
  adj_head : ∀ v ∈ P.head?, D.Adj f v
  adj_last : ∀ v ∈ P.getLast?, D.Adj v g
  term : ∀ u, Rch D (out P) f u → Rch D (out P) u f
  init : ∀ u, Rch D (out P) u g → Rch D (out P) g u
  sep : ¬ Rch D (out P) f g

lemma out_cons (x : V) (P : List V) : out (x :: P) = (out P).erase x := by
  ext v; simp

lemma out_concat (x : V) (P : List V) : out (P ++ [x]) = (out P).erase x := by
  ext v; simp; tauto

/-- If `f` has another out-neighbour outside `P`, then `f :: P` is also good. -/
theorem Good.extend {P : List V} {f g u : V} (G : Good D P f g) (huP : u ∉ P) (huf : u ≠ f)
    (hfu : D.Adj f u) : ∃ f', Good D (f :: P) f' g := by
  have hB : (out P).erase f ⊆ out P := erase_subset _ _
  have hfA : f ∈ out P := mem_out.2 G.hf
  have hgA : g ∈ out P := mem_out.2 G.hg
  have hgf : g ≠ f := fun e => G.sep (e ▸ ReflTransGen.refl)
  have huB : u ∈ (out P).erase f := mem_erase.2 ⟨huf, mem_out.2 huP⟩
  obtain ⟨t, hut, ht⟩ := exists_terminal (Rch D ((out P).erase f)) (fun _ => ReflTransGen.refl)
    (fun _ _ _ => ReflTransGen.trans) u
  have htB := hut.mem huB
  have hft : Rch D (out P) f t := ReflTransGen.head ⟨hfu, hfA, hB huB⟩ (hut.mono hB)
  rcases (G.term t hft).avoid (mem_erase.1 htB).1 with ⟨h1, -⟩ | ⟨w, hw, htw, hwf, -⟩
  · exact absurd rfl h1
  refine ⟨w, ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact List.isChain_cons.2 ⟨G.adj_head, G.chain⟩
  · exact List.nodup_cons.2 ⟨G.hf, G.nodup⟩
  · rw [← mem_out, out_cons]; exact hw
  · rw [← mem_out, out_cons]; exact mem_erase.2 ⟨hgf, hgA⟩
  · intro v hv
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    exact hv ▸ hwf
  · intro v hv
    refine G.adj_last v ?_
    rwa [List.getLast?_cons_of_ne_nil G.ne] at hv
  · rw [out_cons]
    exact fun s hs => (ht s (htw.trans hs)).trans htw
  · rw [out_cons]
    intro s hs
    have hsg := hs.mono hB
    rcases (G.init s hsg).avoid hgf with h1 | ⟨_, -, -, -, h1⟩
    · exact h1.2
    · exact absurd (h1.trans hsg) G.sep
  · rw [out_cons]
    exact fun hh => G.sep (hft.trans (Rch.mono hB (htw.trans hh)))

/-- `P` is a path whose removal leaves a digraph that is not strong. -/
def Disc (D : Digraph V) (P : List V) : Prop :=
  P.IsChain D.Adj ∧ P.Nodup ∧ ∃ a b, a ∉ P ∧ b ∉ P ∧ ¬ Rch D (out P) a b

lemma not_rch_of_sink {P : List V} {z b : V} (hbz : b ≠ z)
    (hz : ∀ c, c ∉ P → D.Adj z c → c = z) : ¬ Rch D (out P) z b := by
  intro hh
  refine hbz ?_
  induction hh with
  | refl => rfl
  | @tail b c _ hbc ih =>
    by_cases e : b = z
    · exact hz _ (mem_out.1 hbc.2.2) (e ▸ hbc.1)
    · exact absurd (ih e) e

/-- A shortest disconnecting path is good. -/
theorem exists_good_of_disc (hstrong : ∀ u v, ReflTransGen D.Adj u v)
    (hd : ∃ P, Disc D P) : ∃ P f g, Good D P f g := by
  classical
  obtain ⟨P, hP, hmin⟩ : ∃ P, Disc D P ∧ ∀ P', Disc D P' → P.length ≤ P'.length := by
    obtain ⟨P, hP, h2⟩ := exists_minimalFor_of_wellFoundedLT (Disc D) List.length hd
    exact ⟨P, hP, fun P' hP' => (le_total _ _).elim id fun h => h2 hP' h⟩
  obtain ⟨hch, hnd, a, b, ha, hb, hab⟩ := hP
  have hne : P ≠ [] := by
    rintro rfl
    refine hab (ReflTransGen.mono (fun x y hxy => ⟨hxy, by simp, by simp⟩) _ _ (hstrong a b))
  obtain ⟨t, hat, ht⟩ := exists_terminal (Rch D (out P)) (fun _ => ReflTransGen.refl)
    (fun _ _ _ => ReflTransGen.trans) a
  obtain ⟨s, hsb, hs⟩ := exists_terminal (fun u v => Rch D (out P) v u)
    (fun _ => ReflTransGen.refl) (fun _ _ _ h1 h2 => ReflTransGen.trans h2 h1) b
  have htA : t ∈ out P := hat.mem (mem_out.2 ha)
  have hsA : s ∈ out P := by
    rcases ReflTransGen.cases_head hsb with e | ⟨c, hc, -⟩
    · exact e ▸ mem_out.2 hb
    · exact hc.2.1
  have hts : ¬ Rch D (out P) t s := fun h => hab (hat.trans (h.trans hsb))
  obtain ⟨w, htw, hwh⟩ : ∃ w, (w ∈ out P ∧ Rch D (out P) t w) ∧ ∀ v ∈ P.head?, D.Adj w v := by
    obtain ⟨x, P1, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [out_cons] at htA ⊢
    have hx : x ∉ P1 := (List.nodup_cons.1 hnd).1
    have : Rch D (out P1) t x := by
      by_contra hcon
      have := hmin P1 ⟨(List.isChain_cons.1 hch).2, (List.nodup_cons.1 hnd).2, t, x,
        mem_out.1 (mem_of_mem_erase htA), hx, hcon⟩
      simp at this
    rcases this.avoid (mem_erase.1 htA).1 with ⟨h1, -⟩ | ⟨w, h0, h1, h2, -⟩
    · exact absurd rfl h1
    · exact ⟨w, ⟨h0, h1⟩, by simpa using h2⟩
  obtain ⟨w', hws, hwl⟩ : ∃ w, (w ∈ out P ∧ Rch D (out P) w s) ∧ ∀ v ∈ P.getLast?, D.Adj v w := by
    obtain ⟨P1, x, rfl⟩ := (List.eq_nil_or_concat' P).resolve_left hne
    rw [out_concat] at hsA ⊢
    obtain ⟨hnd1, -, hdj⟩ := List.nodup_append.1 hnd
    have hx : x ∉ P1 := fun h => hdj x h x (by simp) rfl
    have : Rch D (out P1) x s := by
      by_contra hcon
      have := hmin P1 ⟨(List.isChain_append.1 hch).1, hnd1, x, s, hx,
        mem_out.1 (mem_of_mem_erase hsA), hcon⟩
      simp at this
    rcases this.leave (mem_erase.1 hsA).1 with ⟨h1, -⟩ | ⟨w, h0, h1, h2⟩
    · exact absurd rfl h1
    · exact ⟨w, ⟨h0, h1⟩, by simpa using h2⟩
  exact ⟨P, w, w', hne, hch, hnd, mem_out.1 htw.1, mem_out.1 hws.1, hwh, hwl,
    fun u hu => (ht u (htw.2.trans hu)).trans htw.2,
    fun u hu => hws.2.trans (hs u (hu.trans hws.2)),
    fun h => hts (htw.2.trans (h.trans hws.2))⟩

/-- There is a good path or a Hamiltonian circuit. -/
theorem exists_good_or_circuit [Nontrivial V] (hstrong : ∀ u v, ReflTransGen D.Adj u v) :
    (∃ P f g, Good D P f g) ∨
    ∃ Q : List V, Q ≠ [] ∧ Q.IsChain D.Adj ∧ Q.Nodup ∧ (∀ v, v ∈ Q) ∧
      ∀ x ∈ Q.head?, ∀ z ∈ Q.getLast?, D.Adj z x := by
  classical
  obtain ⟨Q, ⟨hch, hnd⟩, hmax⟩ : ∃ Q : List V, (Q.IsChain D.Adj ∧ Q.Nodup) ∧
      ∀ Q' : List V, Q'.IsChain D.Adj ∧ Q'.Nodup → Q'.length ≤ Q.length := by
    by_contra hcon
    push Not at hcon
    have : ∀ n, ∃ Q : List V, (Q.IsChain D.Adj ∧ Q.Nodup) ∧ n ≤ Q.length := by
      intro n
      induction n with
      | zero => exact ⟨[], by simp, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨Q, hQ, hn⟩ := ih
        obtain ⟨Q', hQ', hlt⟩ := hcon Q hQ
        exact ⟨Q', hQ', by omega⟩
    obtain ⟨Q, hQ, hn⟩ := this (Fintype.card V + 1)
    have := hQ.2.length_le_card
    omega
  have hne : Q ≠ [] := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty V := inferInstance
    simpa using hmax [v] (by simp)
  obtain ⟨Q0, z, rfl⟩ := (List.eq_nil_or_concat' Q).resolve_left hne
  obtain ⟨hnd0, -, hdj⟩ := List.nodup_append.1 hnd
  have hz0 : z ∉ Q0 := fun h => hdj z h z (by simp) rfl
  have hch0 := (List.isChain_append.1 hch).1
  by_cases hall : ∀ v, v ∈ Q0 ++ [z]
  · cases Q0 with
    | nil =>
      obtain ⟨x, hx⟩ := exists_ne z
      exact absurd (hall x) (by simp [hx])
    | cons x mid =>
      by_cases hzx : D.Adj z x
      · refine Or.inr ⟨_, hne, hch, hnd, hall, ?_⟩
        intro x' hx' z' hz'
        rw [List.getLast?_concat] at hz'
        simp at hx' hz'
        rwa [← hx', ← hz']
      · refine Or.inl (exists_good_of_disc hstrong
          ⟨mid, (List.isChain_cons.1 hch0).2, (List.nodup_cons.1 hnd0).2, z, x, ?_,
            (List.nodup_cons.1 hnd0).1, not_rch_of_sink ?_ ?_⟩)
        · exact fun h => hz0 (List.mem_cons_of_mem _ h)
        · rintro rfl; simp at hz0
        · intro c hc hzc
          have := hall c
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at this
          rcases this with rfl | h | h
          · exact absurd hzc hzx
          · exact absurd h hc
          · exact h
  · push Not at hall
    obtain ⟨s, hs⟩ := hall
    refine Or.inl (exists_good_of_disc hstrong ⟨Q0, hch0, hnd0, z, s, hz0,
      fun h => hs (by simp [h]), not_rch_of_sink (fun e => hs (by simp [e])) ?_⟩)
    intro c hc hzc
    by_contra hcz
    have := hmax ((Q0 ++ [z]) ++ [c]) ⟨?_, ?_⟩
    · simp at this
    · refine List.isChain_append.2 ⟨hch, by simp, ?_⟩
      intro x hx y hy
      simp at hx hy
      rwa [← hx, ← hy]
    · refine List.nodup_append.2 ⟨hnd, by simp, ?_⟩
      rintro x hx y hy rfl
      simp at hy
      subst hy
      simp [hc, hcz] at hx

/-- In a longest good path, `f` is a sink of `V \ P`. -/
theorem exists_good_sink (hg : ∃ P f g, Good D P f g) :
    ∃ P f g, Good D P f g ∧ ∀ u, u ∉ P → D.Adj f u → u = f := by
  by_contra hcon
  push Not at hcon
  have : ∀ n, ∃ P f g, Good D P f g ∧ n ≤ P.length := by
    intro n
    induction n with
    | zero => obtain ⟨P, f, g, G⟩ := hg; exact ⟨P, f, g, G, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨P, f, g, G, hn⟩ := ih
      obtain ⟨u, hu, hfu, huf⟩ := hcon P f g G
      obtain ⟨f', G'⟩ := G.extend hu huf hfu
      exact ⟨_, f', g, G', by simpa using hn⟩
  obtain ⟨P, f, g, G, hn⟩ := this (Fintype.card V + 1)
  have := G.nodup.length_le_card
  omega

end Thomasse
