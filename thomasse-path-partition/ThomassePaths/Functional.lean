/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.GoodPath
import Mathlib.Tactic

/-!
# Spanning functional digraphs and arborescences

Theorem 2 of Thomassé, and the step from a connected functional digraph to an arborescence.
-/

@[expose] public section

namespace Thomasse
open Relation Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}

omit [Fintype V] in
/-- The predecessor function of a list without repetitions. -/
lemma exists_pred (P : List V) (hP : P.Nodup) :
    ∃ q : V → V, ∀ i (hi : i + 1 < P.length), q P[i + 1] = P[i] := by
  refine ⟨fun v => if h : P.idxOf v - 1 < P.length then P[P.idxOf v - 1] else v, fun i hi => ?_⟩
  have : P.idxOf P[i + 1] = i + 1 := hP.idxOf_getElem _ _
  have h2 : i < P.length := by omega
  simp [this, h2]

/-- A strong digraph on at least two vertices whose stable sets have at most `a` elements has a
connected spanning functional digraph with at most `a - 1` leaves. -/
theorem exists_functional [Nontrivial V] (hstrong : ∀ u v, ReflTransGen D.Adj u v) (a : ℕ)
    (hst : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ D.Adj u v) → T.card ≤ a) :
    ∃ q : V → V, (∀ v, D.Adj (q v) v) ∧ (∃ c, ∀ v, ∃ n : ℕ, q^[n] v = c) ∧
      ({v | ∀ w, q w ≠ v} : Finset V).card + 1 ≤ a := by
  classical
  rcases exists_good_or_circuit hstrong with hg | ⟨Q, hne, hch, hnd, hall, hcl⟩
  · obtain ⟨P, f, g, G, hsink⟩ := exists_good_sink hg
    have hlen : 0 < P.length := List.length_pos_iff.2 G.ne
    have hhead : D.Adj f P[0] := G.adj_head _ (by simp [List.head?_eq_getElem?, hlen])
    have hlast : D.Adj (P[P.length - 1]) g :=
      G.adj_last _ (by simp [List.getLast?_eq_getElem?, hlen])
    have hgS : g ∈ out P := mem_out.2 G.hg
    -- the roots that we allow
    let R : Finset V := {x ∈ out P | x = g ∨ ((∃ y ∈ P, D.Adj y x) ∧ ¬ Rch D (out P) g x)}
    have hgR : g ∈ R := by simp [R, G.hg]
    have hdom : ∀ v ∈ out P, ∃ r ∈ R, Rch D (out P) r v := by
      intro v hv
      have := hstrong P[0] v
      induction this with
      | refl => exact absurd (List.getElem_mem _) (mem_out.1 hv)
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ out P
        · obtain ⟨r, hr, hrb⟩ := ih hb
          exact ⟨r, hr, hrb.tail ⟨hbc, hb, hv⟩⟩
        · by_cases hgc : Rch D (out P) g c
          · exact ⟨g, hgR, hgc⟩
          · refine ⟨c, ?_, ReflTransGen.refl⟩
            have hb' : b ∈ P := by simpa using hb
            exact mem_filter.2 ⟨hv, Or.inr ⟨⟨b, hb', hbc⟩, hgc⟩⟩
    obtain ⟨p0, h0, F0, hr0⟩ := exists_forest D (out P) R (filter_subset _ _) hdom
    obtain ⟨p, h, F, hr, hl⟩ := lasVergnas_reduce D a hst (out P) p0 h0 F0
    have hrR := hr.trans hr0
    -- `g` is still a root
    have hgroot : p g = g := by
      obtain ⟨r, hr, hrg⟩ := F.exists_root g hgS
      rcases (mem_filter.1 (hrR hr)).2 with rfl | ⟨-, h2⟩
      · exact (mem_roots.1 hr).2
      · exact absurd (G.init r hrg) h2
    -- `f` is a leaf
    have hfleaf : f ∈ leaves (out P) p := by
      refine mem_leaves.2 ⟨mem_out.2 G.hf, fun w hw e => ?_⟩
      by_contra hwf
      have := (F.step w hw (fun e' => hwf (e'.symm.trans e))).1
      exact hwf (hsink w (mem_out.1 hw) (e ▸ this))
    -- an in-neighbour on `P` for each root
    have hY : ∀ x, ∃ y, x ∈ R → y ∈ P ∧ D.Adj y x ∧ (x = g → y = P[P.length - 1]) := by
      intro x
      by_cases hx : x ∈ R
      · rcases eq_or_ne x g with rfl | hxg
        · exact ⟨_, fun _ => ⟨List.getElem_mem _, hlast, fun _ => rfl⟩⟩
        · obtain ⟨⟨y, hy, hyx⟩, -⟩ := (mem_filter.1 hx).2.resolve_left hxg
          exact ⟨y, fun _ => ⟨hy, hyx, fun e => absurd e hxg⟩⟩
      · exact ⟨x, fun h => absurd h hx⟩
    choose Y hY using hY
    obtain ⟨pr, hpr⟩ := exists_pred P G.nodup
    let q : V → V := fun v => if v ∈ P then (if v = P[0] then f else pr v)
      else if p v = v then Y v else p v
    have q0 : q P[0] = f := by simp [q]
    have qs : ∀ i (hi : i + 1 < P.length), q P[i + 1] = P[i] := by
      intro i hi
      have : P[i + 1] ≠ P[0] := by
        rw [Ne, G.nodup.getElem_inj_iff]; omega
      simp [q, this, hpr i hi]
    have qr : ∀ v, v ∉ P → p v = v → q v = Y v := fun v hv e => by simp [q, hv, e]
    have qn : ∀ v, v ∉ P → p v ≠ v → q v = p v := fun v hv e => by simp [q, hv, e]
    have hYR : ∀ v, v ∉ P → p v = v → v ∈ R := fun v hv e =>
      hrR (mem_roots.2 ⟨mem_out.2 hv, e⟩)
    refine ⟨q, ?_, ⟨f, ?_⟩, ?_⟩
    · intro v
      by_cases hv : v ∈ P
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        cases i with
        | zero => rw [q0]; exact hhead
        | succ i => rw [qs i hi]; exact List.isChain_iff_getElem.1 G.chain i hi
      · by_cases e : p v = v
        · rw [qr v hv e]; exact (hY v (hYR v hv e)).2.1
        · rw [qn v hv e]; exact (F.step v (mem_out.2 hv) e).1
    · have hP : ∀ i (hi : i < P.length), ∃ n : ℕ, q^[n] P[i] = f := by
        intro i
        induction i with
        | zero => exact fun _ => ⟨1, q0⟩
        | succ i ih =>
          intro hi
          obtain ⟨n, hn⟩ := ih (by omega)
          exact ⟨n + 1, by rw [Function.iterate_succ_apply, qs i hi, hn]⟩
      intro v
      by_cases hv : v ∈ P
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        exact hP i hi
      · induction hn : h v using Nat.strong_induction_on generalizing v with
        | _ n ih =>
          by_cases e : p v = v
          · obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (hY v (hYR v hv e)).1
            obtain ⟨n, hn⟩ := hP i hi
            exact ⟨n + 1, by rw [Function.iterate_succ_apply, qr v hv e, ← hi', hn]⟩
          · obtain ⟨n, hn⟩ := ih _ (hn ▸ (F.step v (mem_out.2 hv) e).2) (p v)
              (mem_out.1 (F.mem v (mem_out.2 hv))) rfl
            exact ⟨n + 1, by rw [Function.iterate_succ_apply, qn v hv e, hn]⟩
    · have hsub : ({v | ∀ w, q w ≠ v} : Finset V) ⊆ (leaves (out P) p).erase f := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        by_cases hvP : v ∈ P
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvP
          by_cases hi' : i + 1 < P.length
          · exact absurd (qs i hi') (hv _)
          · refine absurd ?_ (hv g)
            rw [qr g G.hg hgroot, (hY g hgR).2.2 rfl]
            congr 1; omega
        · refine mem_erase.2 ⟨fun e => hv P[0] (q0.trans e.symm),
            mem_leaves.2 ⟨mem_out.2 hvP, fun w hw e => ?_⟩⟩
          by_contra hwv
          exact hv w ((qn w (mem_out.1 hw) (fun e' => hwv (e'.symm.trans e))).trans e)
      have := card_le_card hsub
      rw [card_erase_of_mem hfleaf] at this
      have := card_pos.2 ⟨f, hfleaf⟩
      omega
  · -- a Hamiltonian circuit has no leaves
    have hlen : 0 < Q.length := List.length_pos_iff.2 hne
    obtain ⟨pr, hpr⟩ := exists_pred Q hnd
    let q : V → V := fun v => if v = Q[0] then Q[Q.length - 1] else pr v
    have q0 : q Q[0] = Q[Q.length - 1] := by simp [q]
    have qs : ∀ i (hi : i + 1 < Q.length), q Q[i + 1] = Q[i] := by
      intro i hi
      have : Q[i + 1] ≠ Q[0] := by
        rw [Ne, hnd.getElem_inj_iff]; omega
      simp [q, this, hpr i hi]
    refine ⟨q, ?_, ⟨Q[0], ?_⟩, ?_⟩
    · intro v
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
      cases i with
      | zero =>
        rw [q0]
        exact hcl _ (by simp [List.head?_eq_getElem?, hlen]) _
          (by simp [List.getLast?_eq_getElem?, hlen])
      | succ i => rw [qs i hi]; exact List.isChain_iff_getElem.1 hch i hi
    · intro v
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
      induction i with
      | zero => exact ⟨0, rfl⟩
      | succ i ih =>
        obtain ⟨n, hn⟩ := ih (by omega)
        exact ⟨n + 1, by rw [Function.iterate_succ_apply, qs i hi, hn]⟩
    · have : ({v | ∀ w, q w ≠ v} : Finset V) = ∅ := by
        refine filter_eq_empty_iff.2 fun v _ hv => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
        by_cases hi' : i + 1 < Q.length
        · exact hv _ (qs i hi')
        · refine hv Q[0] (q0.trans ?_)
          congr 1; omega
      rw [this, card_empty, zero_add]
      simpa using hst {Q[0]} (by simp)

omit [DecidableEq V] in
/-- Removing an arc of the cycle of a connected functional digraph gives an arborescence. -/
theorem arborescence_of_functional [DecidableEq V] (q : V → V) (hadj : ∀ v, D.Adj (q v) v)
    (hc : ∃ c, ∀ v, ∃ n : ℕ, q^[n] v = c) (k : ℕ) (hk : 1 ≤ k)
    (hl : ({v | ∀ w, q w ≠ v} : Finset V).card ≤ k) :
    ∃ (r : V) (p : V → V), p r = r ∧ (∀ v, v ≠ r → D.Adj (p v) v) ∧
      (∀ v, ∃ n : ℕ, p^[n] v = r) ∧ ({v | ∀ w, w ≠ r → p w ≠ v} : Finset V).card ≤ k := by
  obtain ⟨c, hc⟩ := hc
  -- it suffices to find a root reached by all vertices and with few leaves
  suffices H : ∃ r, (∀ v, ∃ n : ℕ, q^[n] v = r) ∧
      ({v | ∀ w, w ≠ r → q w ≠ v} : Finset V).card ≤ k by
    obtain ⟨r, hr, hcard⟩ := H
    refine ⟨r, Function.update q r r, by simp, fun v hv => by simpa [hv] using hadj v, ?_, ?_⟩
    · intro v
      obtain ⟨n, hn⟩ := hr v
      induction n generalizing v with
      | zero => exact ⟨0, hn⟩
      | succ n ih =>
        rcases eq_or_ne v r with rfl | hv
        · exact ⟨0, rfl⟩
        · obtain ⟨m, hm⟩ := ih (q v) hn
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, Function.update_of_ne hv, hm]⟩
    · refine le_trans (card_le_card fun v hv => ?_) hcard
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact fun w hw e => hv w hw ((Function.update_of_ne hw _ _).trans e)
  by_cases hinj : Function.Injective q
  · refine ⟨c, hc, le_trans (card_le_one.2 ?_) hk⟩
    have : ∀ v ∈ ({v | ∀ w, w ≠ c → q w ≠ v} : Finset V), v = q c := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨w, rfl⟩ := Finite.surjective_of_injective hinj v
      by_contra hw
      exact hv w (fun e => hw (e ▸ rfl)) rfl
    exact fun a ha b hb => (this a ha).trans (this b hb).symm
  · -- `c` is periodic, and some `b` that is not periodic has a periodic parent
    have hcper : c ∈ Function.periodicPts q := by
      obtain ⟨n, hn⟩ := hc (q c)
      exact ⟨n + 1, Nat.succ_pos _, hn⟩
    obtain ⟨b, hb, hqb⟩ : ∃ b, b ∉ Function.periodicPts q ∧ q b ∈ Function.periodicPts q := by
      by_contra hcon
      push Not at hcon
      refine hinj ?_
      have hall : ∀ v, v ∈ Function.periodicPts q := by
        intro v
        obtain ⟨n, hn⟩ := hc v
        induction n generalizing v with
        | zero => exact (show v = c from hn) ▸ hcper
        | succ n ih =>
          by_contra hv
          exact hcon v hv (ih (q v) hn)
      exact Finite.injective_iff_surjective.2 fun v => by
        obtain ⟨n, hn, hv⟩ := hall v
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact ⟨q^[m] v, (Function.iterate_succ_apply' q m v).symm.trans hv⟩
    obtain ⟨N, hN, hNb⟩ := hqb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    -- the child of `q b` on the cycle
    set a := q^[m] (q b) with ha
    have hqa : q a = q b := (Function.iterate_succ_apply' q m (q b)).symm.trans hNb
    have haper : Function.IsPeriodicPt q (m + 1) a := by
      change q^[m + 1] a = a
      rw [Function.iterate_succ_apply, hqa]
    have hab : b ≠ a := fun e => hb (e ▸ ⟨m + 1, Nat.succ_pos _, haper⟩)
    refine ⟨a, fun v => ?_, le_trans (card_le_card ?_) hl⟩
    · obtain ⟨n, hn⟩ := hc a
      obtain ⟨j, hj⟩ := hc v
      have h1 : q^[(m + 1) * n] a = a := haper.mul_const n
      have h2 : (m + 1) * n = m * n + n := by ring
      refine ⟨m * n + j, ?_⟩
      rw [Function.iterate_add_apply, hj, ← hn, ← Function.iterate_add_apply, ← h2, h1]
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      intro w hw
      rcases eq_or_ne w a with rfl | hwa
      · exact hv b hab (hqa.symm.trans hw)
      · exact hv w hwa hw

end Thomasse
