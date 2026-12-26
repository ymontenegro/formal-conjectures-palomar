/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Walks
public import Mader.Partitions
public import Mathlib.Data.Set.Finite.Range

/-!
# The exchange step

This is the last part of the proof of Schrijver. `P` is a packing for the labels in which `x` is
separated from its class, and `Q` one for the labels in which `u` is added to that class. Among the
packings of the second kind with no terminal in the interior of a path, `Q` is chosen with the least
number of edges not used by `P`.
-/

@[expose] public section

namespace SimpleGraph
namespace Mader
variable {V ι : Type*} {G : SimpleGraph V} {s : V → Option ι} {m : ℕ}

def reversePath (P : G.SPath s) : G.SPath s :=
  ⟨P.b, P.a, P.walk.reverse, P.isPath.reverse, P.hb, P.ha, Ne.symm P.ne⟩

theorem reverse_packing (Q : Fin m → G.SPath s) (hQ : IsPacking Q) :
    IsPacking (fun j => reversePath (Q j)) := by
  intro j k hjk v hv hw
  exact hQ j k hjk (by simpa [reversePath] using hv) (by simpa [reversePath] using hw)

theorem reverse_packing_edges (Q : Fin m → G.SPath s) :
    packingEdges (fun j => reversePath (Q j)) = packingEdges Q := by
  ext e
  simp [packingEdges, reversePath]

theorem reverse_strict (Q : G.SPath s) (hQ : Q.Strict) : (reversePath Q).Strict := by
  intro v hv hs
  exact (hQ v (by simpa [reversePath] using hv) hs).symm

/-- Replacing one member, and changing the labels of the others, preserves a packing. -/
theorem replace_relabel {κ : Type*} {t : V → Option κ}
    (Q : Fin m → G.SPath s) (hQ : IsPacking Q) (j : Fin m) (R : G.SPath t)
    (hR : ∀ k, k ≠ j → R.walk.support.Disjoint (Q k).walk.support)
    (good : ∀ k, k ≠ j → (t (Q k).a).isSome ∧ (t (Q k).b).isSome ∧
      t (Q k).a ≠ t (Q k).b) :
    ∃ Q' : Fin m → G.SPath t, IsPacking Q' := by
  classical
  have hex : ∀ k, ∃ X : G.SPath t,
      X.walk.support = if k = j then R.walk.support else (Q k).walk.support := by
    intro k
    by_cases hk : k = j
    · exact ⟨R, by simp [hk]⟩
    · obtain ⟨ha,hb,hne⟩ := good k hk
      exact ⟨⟨(Q k).a, (Q k).b, (Q k).walk, (Q k).isPath, ha, hb, hne⟩, by simp [hk]⟩
  choose Q' heq using hex
  refine ⟨Q', ?_⟩
  intro k l hkl
  rw [heq k, heq l]
  by_cases hk : k = j
  · subst k
    simpa [Ne.symm hkl] using hR l (Ne.symm hkl)
  · by_cases hl : l = j
    · subst l
      simpa [hk] using (hR k hk).symm
    · simpa [hk, hl] using hQ k l hkl

def endpoint (P : Fin m → G.SPath s) (j : Fin m × Bool) : V :=
  if j.2 then (P j.1).b else (P j.1).a

theorem endpoint_mem (P : Fin m → G.SPath s) (j : Fin m × Bool) :
    endpoint P j ∈ (P j.1).walk.support := by
  rcases j with ⟨j, b⟩
  cases b <;> simp [endpoint]

theorem endpoint_injective (P : Fin m → G.SPath s) (hP : IsPacking P) :
    Function.Injective (endpoint P) := by
  rintro ⟨j, b⟩ ⟨k, c⟩ h
  have hjk : j = k := by
    by_contra hjk
    exact hP j k hjk (endpoint_mem P (j,b)) (h ▸ endpoint_mem P (k,c))
  subst k
  have hne : (P j).a ≠ (P j).b := fun e => (P j).ne (congrArg s e)
  cases b <;> cases c <;> simp_all [endpoint]

theorem terminal_not_mem_of_not_endpoint (Q : Fin m → G.SPath s)
    (hs : ∀ j, (Q j).Strict) {r : V} (hr : (s r).isSome)
    (hn : r ∉ Set.range (endpoint Q)) : ∀ j, r ∉ (Q j).walk.support := by
  intro j hj
  rcases hs j r hj hr with h | h
  · exact hn ⟨(j,false), by simpa [endpoint] using h.symm⟩
  · exact hn ⟨(j,true), by simpa [endpoint] using h.symm⟩

/-- Two packings of the same size have equally many ends, so if `Q` has an end `u` that is not an
end of `P`, some end of `P` is not an end of `Q`. -/
theorem exists_endpoint_not_endpoint {κ : Type*} {t : V → Option κ}
    (P : Fin m → G.SPath s) (hP : IsPacking P)
    (Q : Fin m → G.SPath t) (hQ : IsPacking Q) (u : V)
    (huQ : u ∈ Set.range (endpoint Q)) (huP : u ∉ Set.range (endpoint P)) :
    ∃ z : Fin m × Bool, endpoint P z ∉ Set.range (endpoint Q) := by
  classical
  by_contra! h
  have hsub : Set.range (endpoint P) ⊆ Set.range (endpoint Q) := by
    rintro _ ⟨z,rfl⟩
    exact h z
  have hlt : (Set.range (endpoint P)).ncard < (Set.range (endpoint Q)).ncard :=
    Set.ncard_lt_ncard ⟨hsub, fun hrev => huP (hrev huQ)⟩ (Set.finite_range _)
  rw [Set.ncard_range_of_injective (endpoint_injective P hP),
    Set.ncard_range_of_injective (endpoint_injective Q hQ)] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Trimming a packing does not add edges. -/
theorem packing_strict_edges (P : Fin m → G.SPath s) (hP : IsPacking P) :
    ∃ Q : Fin m → G.SPath s, IsPacking Q ∧ (∀ j, (Q j).Strict) ∧
      packingEdges Q ⊆ packingEdges P := by
  classical
  choose Q hstrict hsupport hdarts using fun j => (P j).exists_strict
  refine ⟨Q, (fun i j hij v hi hj => hP i j hij (hsupport i v hi) (hsupport j v hj)),
    hstrict, ?_⟩
  rintro e ⟨j, he⟩
  refine ⟨j, ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨d, hdarts j d hd, rfl⟩

/-- Trimming does not increase the number of edges outside `F`. -/
theorem strict_cost_le [Finite V] (P : Fin m → G.SPath s) (hP : IsPacking P)
    (F : Set (Sym2 V)) :
    ∃ Q : Fin m → G.SPath s, IsPacking Q ∧ (∀ j, (Q j).Strict) ∧
      (packingEdges Q \ F).ncard ≤ (packingEdges P \ F).ncard := by
  obtain ⟨Q, hQ, hs, he⟩ := packing_strict_edges P hP
  exact ⟨Q, hQ, hs, Set.ncard_le_ncard (fun _ hx => ⟨he hx.1, hx.2⟩)⟩

/-- A trimmed packing with the least number of edges outside `F`. -/
theorem minimal_strict_packing [Finite V] (F : Set (Sym2 V))
    (hex : ∃ Q : Fin m → G.SPath s, IsPacking Q) :
    ∃ Q : Fin m → G.SPath s, IsPacking Q ∧ (∀ j, (Q j).Strict) ∧
      ∀ R : Fin m → G.SPath s, IsPacking R → (∀ j, (R j).Strict) →
        (packingEdges Q \ F).ncard ≤ (packingEdges R \ F).ncard := by
  obtain ⟨P, hP⟩ := hex
  obtain ⟨P', hP', hs, _⟩ := packing_strict_edges P hP
  obtain ⟨Q, hQ⟩ := exists_minimalFor_of_wellFoundedLT
    (fun Q : Fin m → G.SPath s => IsPacking Q ∧ ∀ j, (Q j).Strict)
    (fun Q => (packingEdges Q \ F).ncard) ⟨P', hP', hs⟩
  refine ⟨Q, hQ.prop.1, hQ.prop.2, fun R hR hsR => ?_⟩
  exact le_of_not_gt (hQ.not_lt ⟨hR, hsR⟩)

private theorem update_support (Q : Fin m → G.SPath s) (j : Fin m) (R : G.SPath s)
    (k : Fin m) : (Function.update Q j R k).walk.support =
      if k = j then R.walk.support else (Q k).walk.support := by
  by_cases h : k = j
  · subst k
    exact (congrArg (fun X : G.SPath s => X.walk.support) (Function.update_self j R Q)).trans
      (ite_eq_left rfl).symm
  · exact (congrArg (fun X : G.SPath s => X.walk.support) (Function.update_of_ne h R Q)).trans
      (ite_eq_right h).symm

private theorem update_edges (Q : Fin m → G.SPath s) (j : Fin m) (R : G.SPath s)
    (k : Fin m) : (Function.update Q j R k).walk.edges =
      if k = j then R.walk.edges else (Q k).walk.edges := by
  by_cases h : k = j
  · subst k
    exact (congrArg (fun X : G.SPath s => X.walk.edges) (Function.update_self j R Q)).trans
      (ite_eq_left rfl).symm
  · exact (congrArg (fun X : G.SPath s => X.walk.edges) (Function.update_of_ne h R Q)).trans
      (ite_eq_right h).symm

/-- Replacing one member by a path that avoids the others. -/
theorem packing_update (Q : Fin m → G.SPath s) (hQ : IsPacking Q)
    (j : Fin m) (R : G.SPath s)
    (hR : ∀ k, k ≠ j → R.walk.support.Disjoint (Q k).walk.support) :
    IsPacking (Function.update Q j R) := by
  intro k l hkl
  by_cases hk : k = j
  · subst k
    simpa [update_support, hkl.symm] using hR l hkl.symm
  · by_cases hl : l = j
    · subst l
      simpa [update_support, hk] using (hR k hk).symm
    · simpa only [update_support, ite_eq_right hk, ite_eq_right hl] using hQ k l hkl

/-- Vertex-disjoint walks are edge-disjoint. -/
theorem edges_disjoint_of_support_disjoint {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d) (h : p.support.Disjoint q.support) :
    p.edges.Disjoint q.edges := by
  intro e hep heq
  induction e using Sym2.inductionOn with
  | mk x y => exact h (p.fst_mem_support_of_mem_edges hep) (q.fst_mem_support_of_mem_edges heq)

/-- If the new edges are in `F` and an edge outside `F` disappears, the number of edges outside `F`
decreases. -/
theorem cost_lt_of_removed_edge [Finite V]
    (Q R : Fin m → G.SPath s) (F : Set (Sym2 V))
    (hsub : packingEdges R ⊆ packingEdges Q ∪ F)
    (e : Sym2 V) (heQ : e ∈ packingEdges Q) (heF : e ∉ F)
    (heR : e ∉ packingEdges R) :
    (packingEdges R \ F).ncard < (packingEdges Q \ F).ncard := by
  apply Set.ncard_lt_ncard (ht := Set.toFinite _)
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ⟨(hsub hx.1).resolve_right hx.2, hx.2⟩
  · intro h
    exact heR (h ⟨heQ, heF⟩).1

/-- Rerouting the initial part `A` of `Q j` along `R`, where `R` first meets the packing in `w`,
gives a packing with fewer edges outside `F`, provided that `A` has an edge outside `F`. -/
theorem reroute_decreases [Finite V]
    (Q : Fin m → G.SPath s) (hQ : IsPacking Q) (j : Fin m)
    (w r : V) (A : G.Walk (Q j).a w) (B : G.Walk w (Q j).b)
    (split : (Q j).walk = A.append B) (R : G.Walk r w) (hR : R.IsPath)
    (first : ∀ v ∈ R.support, ∀ k, v ∈ (Q k).walk.support → v = w)
    (hr : (s r).isSome) (hne : s r ≠ s (Q j).b)
    (F : Set (Sym2 V)) (hRF : ∀ e ∈ R.edges, e ∈ F)
    (e : Sym2 V) (heA : e ∈ A.edges) (heF : e ∉ F) :
    ∃ Q' : Fin m → G.SPath s, IsPacking Q' ∧
      (packingEdges Q' \ F).ncard < (packingEdges Q \ F).ncard := by
  classical
  have hab : (A.append B).IsPath := split ▸ (Q j).isPath
  have hB := hab.of_append_right
  have hBA : B.support ⊆ (Q j).walk.support := by
    rw [split]
    exact Walk.support_subset_support_append_right _ _
  have hpath : (R.append B).IsPath :=
    append_path R B hR hB (fun v hv hb => first v hv j (hBA hb))
  let new : G.SPath s := ⟨r, (Q j).b, R.append B, hpath, hr, (Q j).hb, hne⟩
  let Q' := Function.update Q j new
  have hw : w ∈ (Q j).walk.support := hBA B.start_mem_support
  have hnew : ∀ k, k ≠ j → new.walk.support.Disjoint (Q k).walk.support := by
    intro k hkj
    apply append_disjoint
    · intro v hv hvk
      have hvw := first v hv k hvk
      subst v
      exact hQ j k hkj.symm hw hvk
    · exact fun v hv hvk => hQ j k hkj.symm (hBA hv) hvk
  refine ⟨Q', packing_update Q hQ j new hnew, ?_⟩
  apply cost_lt_of_removed_edge Q Q' F ?_ e ?_ heF ?_
  · rintro f ⟨k, hk⟩
    by_cases hkj : k = j
    · subst k
      change f ∈ (Q' j).walk.edges at hk
      rw [show (Q' j).walk.edges = new.walk.edges by simp [Q', update_edges]] at hk
      change f ∈ (R.append B).edges at hk
      simp only [Walk.edges_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact Or.inr (hRF f hk)
      · exact Or.inl ⟨j, by rw [split]; simp [hk]⟩
    · have hk' : f ∈ (Q k).walk.edges := by simpa only [Q', update_edges, ite_eq_right hkj] using hk
      exact Or.inl ⟨k, hk'⟩
  · exact ⟨j, by rw [split]; simp [heA]⟩
  · rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst k
      rw [show (Q' j).walk.edges = new.walk.edges by simp [Q', update_edges]] at hk
      change e ∈ (R.append B).edges at hk
      simp only [Walk.edges_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact heF (hRF e hk)
      · exact ((Walk.isTrail_append A B).mp hab.isTrail).2.2 heA hk
    · have hk' : e ∈ (Q k).walk.edges := by simpa only [Q', update_edges, ite_eq_right hkj] using hk
      have hej : e ∈ (Q j).walk.edges := by rw [split]; simp [heA]
      exact edges_disjoint_of_support_disjoint _ _ (hQ j k (Ne.symm hkj)) hej hk'

/-- By minimality, the part of `Q j` that can be rerouted uses only edges of `F`. The rerouted
packing is trimmed before it is compared. -/
theorem branch_subset_of_minimal [Finite V]
    (Q : Fin m → G.SPath s) (hQ : IsPacking Q) (j : Fin m)
    (w r : V) (A : G.Walk (Q j).a w) (B : G.Walk w (Q j).b)
    (split : (Q j).walk = A.append B) (R : G.Walk r w) (hR : R.IsPath)
    (first : ∀ v ∈ R.support, ∀ k, v ∈ (Q k).walk.support → v = w)
    (hr : (s r).isSome) (hne : s r ≠ s (Q j).b)
    (F : Set (Sym2 V)) (hRF : ∀ e ∈ R.edges, e ∈ F)
    (hmin : ∀ Q' : Fin m → G.SPath s, IsPacking Q' → (∀ k, (Q' k).Strict) →
      (packingEdges Q \ F).ncard ≤ (packingEdges Q' \ F).ncard) :
    ∀ e ∈ A.edges, e ∈ F := by
  intro e he
  by_contra heF
  obtain ⟨Q', hQ', hlt⟩ := reroute_decreases Q hQ j w r A B split R hR first hr hne F hRF e he heF
  obtain ⟨Q'', hQ'', hs, hle⟩ := strict_cost_le Q' hQ' F
  exact (not_lt_of_ge (hmin Q'' hQ'' hs)) (lt_of_le_of_lt hle hlt)

/-- The same for the final part of `Q j`. -/
theorem other_branch_subset_of_minimal [Finite V]
    (Q : Fin m → G.SPath s) (hQ : IsPacking Q) (j : Fin m)
    (w r : V) (A : G.Walk (Q j).a w) (B : G.Walk w (Q j).b)
    (split : (Q j).walk = A.append B) (R : G.Walk r w) (hR : R.IsPath)
    (first : ∀ v ∈ R.support, ∀ k, v ∈ (Q k).walk.support → v = w)
    (hr : (s r).isSome) (hne : s r ≠ s (Q j).a)
    (F : Set (Sym2 V)) (hRF : ∀ e ∈ R.edges, e ∈ F)
    (hmin : ∀ Q' : Fin m → G.SPath s, IsPacking Q' → (∀ k, (Q' k).Strict) →
      (packingEdges Q \ F).ncard ≤ (packingEdges Q' \ F).ncard) :
    ∀ e ∈ B.edges, e ∈ F := by
  let Qr := fun k => reversePath (Q k)
  have hsplit : (Qr j).walk = B.reverse.append A.reverse := by
    change (Q j).walk.reverse = _
    rw [split, Walk.reverse_append]
  have hfirst : ∀ v ∈ R.support, ∀ k, v ∈ (Qr k).walk.support → v = w := by
    intro v hv k hk
    exact first v hv k (by simpa [Qr, reversePath] using hk)
  have hminr : ∀ Q' : Fin m → G.SPath s, IsPacking Q' → (∀ k, (Q' k).Strict) →
      (packingEdges Qr \ F).ncard ≤ (packingEdges Q' \ F).ncard := by
    intro Q' hQ' hs
    simpa only [Qr, reverse_packing_edges] using hmin Q' hQ' hs
  have h := branch_subset_of_minimal Qr (reverse_packing Q hQ) j w r
    B.reverse A.reverse hsplit R hR hfirst hr hne F hRF hminr
  intro e he
  apply h e
  change e ∈ B.reverse.edges
  rw [Walk.edges_reverse]
  exact List.mem_reverse.mpr he

/-- A path that avoids the added terminal `u` is an `S`-path for the original labels. -/
theorem add_good [DecidableEq V] (u : V) (i : ι)
    (Q : G.SPath (addLabel s u i)) (hu : u ∉ Q.walk.support) :
    (s Q.a).isSome ∧ (s Q.b).isSome ∧ s Q.a ≠ s Q.b := by
  have ha : Q.a ≠ u := fun e => hu
    ((congrArg (fun v : V => v ∈ Q.walk.support) e).mp Q.walk.start_mem_support)
  have hb : Q.b ≠ u := fun e => hu
    ((congrArg (fun v : V => v ∈ Q.walk.support) e).mp Q.walk.end_mem_support)
  have h1 := Q.ha
  have h2 := Q.hb
  have h3 := Q.ne
  simp only [addLabel, Function.update_of_ne ha, Function.update_of_ne hb] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- The end of the exchange when the path from `r` meets `Q`, first in the vertex `w` of `Q k`, and
the final end of `Q k` is not in the class of `r`. -/
theorem close_oriented [Finite V] [DecidableEq V] {κ : Type*} {t : V → Option κ}
    (u : V) (i : ι) (hu : s u = none)
    (P : Fin m → G.SPath t) (hP : IsPacking P) (j : Fin m)
    (Q : Fin m → G.SPath (addLabel s u i)) (hQ : IsPacking Q)
    (hstrict : ∀ k, (Q k).Strict) (k₀ : Fin m) (huQ : u ∈ (Q k₀).walk.support)
    (r z : V) (p : G.Walk r z) (hp : p.IsPath)
    (hsupp : ∀ v, v ∈ p.support ↔ v ∈ (P j).walk.support)
    (hedges : ∀ e, e ∈ p.edges ↔ e ∈ (P j).walk.edges)
    (hr : (s r).isSome) (hz : (s z).isSome)
    (hterm : ∀ v ∈ p.support, (s v).isSome → v = r ∨ v = z)
    (hsame : s r = s z → u ∈ p.support ∧ s r = some i)
    (humem : u ∈ p.support → s r = some i ∧ s z = some i)
    (hrQ : ∀ k, r ∉ (Q k).walk.support)
    (w : V) (R : G.Walk r w) (Z : G.Walk w z) (hpR : p = R.append Z)
    (first : ∀ v ∈ R.support, ∀ k, v ∈ (Q k).walk.support → v = w)
    (k : Fin m) (A : G.Walk (Q k).a w) (B : G.Walk w (Q k).b)
    (hqsplit : (Q k).walk = A.append B)
    (hbne : addLabel s u i r ≠ addLabel s u i (Q k).b)
    (hmin : ∀ Q' : Fin m → G.SPath (addLabel s u i), IsPacking Q' →
      (∀ k, (Q' k).Strict) → (packingEdges Q \ packingEdges P).ncard ≤
        (packingEdges Q' \ packingEdges P).ncard) :
    ∃ Q' : Fin m → G.SPath s, IsPacking Q' := by
  have hru : r ≠ u := by intro e; simp [e, hu] at hr
  have hzu : z ≠ u := by intro e; simp [e, hu] at hz
  have hrlab : addLabel s u i r = s r := Function.update_of_ne hru _ _
  have hzlab : addLabel s u i z = s z := Function.update_of_ne hzu _ _
  have hRp : R.IsPath := hpR ▸ hp |>.of_append_left
  have hQpath : (A.append B).IsPath := hqsplit ▸ (Q k).isPath
  have hAp := hQpath.of_append_left
  have hBp := hQpath.of_append_right
  have hRA : R.edges ⊆ p.edges := by rw [hpR]; simp
  have hRF : ∀ e ∈ R.edges, e ∈ packingEdges P := fun e he =>
    ⟨j, (hedges e).mp (hRA he)⟩
  have hAs := branch_subset_of_minimal Q hQ k w r A B hqsplit R hRp first
    (hrlab ▸ hr) hbne (packingEdges P) hRF hmin
  have hwP : w ∈ (P j).walk.support := by
    apply (hsupp w).mp
    rw [hpR]
    exact Walk.support_subset_support_append_left _ _ R.end_mem_support
  have hAin := anchored_in_packing P hP j A.reverse hwP
    (fun e he => hAs e (by simpa using he))
  have haP : (Q k).a ∈ p.support := by
    apply (hsupp _).mpr
    exact hAin.1 A.reverse.end_mem_support
  have haR : (Q k).a ≠ r := fun e => hrQ k (e ▸ (Q k).walk.start_mem_support)
  have hbR : (Q k).b ≠ r := fun e => hrQ k (e ▸ (Q k).walk.end_mem_support)
  have ha_u : (Q k).a = u := by
    by_contra hau
    have haSome : (s (Q k).a).isSome := by
      simpa only [addLabel, Function.update_of_ne hau] using (Q k).ha
    have haz : (Q k).a = z := (hterm _ haP haSome).resolve_left haR
    by_cases hequal : s r = s z
    · obtain ⟨huP, hri⟩ := hsame hequal
      have hbi : addLabel s u i (Q k).b ≠ some i := by
        rw [hrlab, hri] at hbne
        exact Ne.symm hbne
      have hbu : (Q k).b ≠ u := by
        intro h
        exact hbi (by simp [h, addLabel])
      have hconcat : (R.append A.reverse).IsPath := append_path R A.reverse hRp hAp.reverse
        (fun v hv hav => first v hv k (by
          rw [hqsplit]
          exact Walk.support_subset_support_append_left _ _ (by simpa using hav)))
      have hconcatEdges : (R.append A.reverse).edges ⊆ p.edges := by
        intro e he
        simp only [Walk.edges_append, List.mem_append] at he
        rcases he with he | he
        · exact hRA he
        · exact (hedges e).mpr (hAin.2 he)
      have hUconcat : u ∈ (R.append A.reverse).support := by
        cases haz
        have heq := path_eq_of_edges_subset p (R.append A.reverse) hp hconcat hconcatEdges
        rwa [heq]
      have huThis : u ∈ (Q k).walk.support := by
        rcases (Walk.mem_support_append_iff _ _).mp hUconcat with h | h
        · have huw := first u h k₀ huQ
          apply (congrArg (fun v : V => v ∈ (Q k).walk.support) huw).mpr
          rw [hqsplit]
          exact Walk.support_subset_support_append_right _ _ B.start_mem_support
        · rw [hqsplit]
          exact Walk.support_subset_support_append_left _ _ (by simpa using h)
      rcases hstrict k u huThis (by simp [addLabel]) with h | h
      · exact hau h.symm
      · exact hbu h.symm
    · have hane : addLabel s u i r ≠ addLabel s u i (Q k).a := by
        simpa only [haz, hrlab, hzlab] using hequal
      have hBs := other_branch_subset_of_minimal Q hQ k w r A B hqsplit R hRp first
        (hrlab ▸ hr) hane (packingEdges P) hRF hmin
      have hBin := anchored_in_packing P hP j B hwP hBs
      have hbP : (Q k).b ∈ p.support := (hsupp _).mpr (hBin.1 B.end_mem_support)
      have hbu : (Q k).b ≠ u := by
        intro he
        have h := humem (he ▸ hbP)
        exact hequal (h.1.trans h.2.symm)
      have hbSome : (s (Q k).b).isSome := by
        simpa only [addLabel, Function.update_of_ne hbu] using (Q k).hb
      have hbz := (hterm _ hbP hbSome).resolve_left hbR
      exact (Q k).ne (by rw [haz, hbz])
  have huP : u ∈ p.support := ha_u ▸ haP
  have hri := (humem huP).1
  have hbu : (Q k).b ≠ u := fun he => (Q k).ne (by rw [ha_u, he])
  have hbSome : (s (Q k).b).isSome := by
    simpa only [addLabel, Function.update_of_ne hbu] using (Q k).hb
  have hrb : s r ≠ s (Q k).b := by
    simpa only [hrlab, addLabel, Function.update_of_ne hbu] using hbne
  have hBsub : B.support ⊆ (Q k).walk.support := by
    rw [hqsplit]; exact Walk.support_subset_support_append_right _ _
  have hnewPath := append_path R B hRp hBp
    (fun v hv hb => first v hv k (hBsub hb))
  let new : G.SPath s := ⟨r, (Q k).b, R.append B, hnewPath, hr, hbSome, hrb⟩
  apply replace_relabel Q hQ k new
  · intro l hl
    apply append_disjoint
    · intro v hv hvl
      have hvw := first v hv l hvl
      subst v
      exact hQ k l hl.symm (hBsub B.start_mem_support) hvl
    · exact fun v hv hvl => hQ k l hl.symm (hBsub hv) hvl
  · intro l hl
    exact add_good u i (Q l) (fun hul => hQ k l hl.symm
      ((congrArg (fun v : V => v ∈ (Q k).walk.support) ha_u).mp
        (Q k).walk.start_mem_support) hul)

/-- The exchange, starting from an end `r` of a path of `P` that is on no path of `Q`. -/
theorem close_free_endpoint [Finite V] [DecidableEq V] {κ : Type*} {t : V → Option κ}
    (u : V) (i : ι) (hu : s u = none)
    (P : Fin m → G.SPath t) (hP : IsPacking P) (j : Fin m)
    (Q : Fin m → G.SPath (addLabel s u i)) (hQ : IsPacking Q)
    (hstrict : ∀ k, (Q k).Strict) (k₀ : Fin m) (huQ : u ∈ (Q k₀).walk.support)
    (r z : V) (p : G.Walk r z) (hp : p.IsPath)
    (hsupp : ∀ v, v ∈ p.support ↔ v ∈ (P j).walk.support)
    (hedges : ∀ e, e ∈ p.edges ↔ e ∈ (P j).walk.edges)
    (hr : (s r).isSome) (hz : (s z).isSome)
    (hterm : ∀ v ∈ p.support, (s v).isSome → v = r ∨ v = z)
    (hsame : s r = s z → u ∈ p.support ∧ s r = some i)
    (humem : u ∈ p.support → s r = some i ∧ s z = some i)
    (hrQ : ∀ k, r ∉ (Q k).walk.support)
    (hmin : ∀ Q' : Fin m → G.SPath (addLabel s u i), IsPacking Q' →
      (∀ k, (Q' k).Strict) → (packingEdges Q \ packingEdges P).ncard ≤
        (packingEdges Q' \ packingEdges P).ncard) :
    ∃ Q' : Fin m → G.SPath s, IsPacking Q' := by
  classical
  let S : Set V := {v | ∃ k, v ∈ (Q k).walk.support}
  by_cases hhit : ∃ v ∈ p.support, v ∈ S
  · obtain ⟨w,R,Z,hpR,hw,hfirst⟩ := first_hit p S hhit
    obtain ⟨k,hwk⟩ := hw
    have first : ∀ v ∈ R.support, ∀ k, v ∈ (Q k).walk.support → v = w :=
      fun v hv k hk => hfirst v hv ⟨k,hk⟩
    by_cases hbne : addLabel s u i r ≠ addLabel s u i (Q k).b
    · obtain ⟨A,B,_,_,hab⟩ := cut_path (Q k).walk (Q k).isPath hwk
      exact close_oriented u i hu P hP j Q hQ hstrict k₀ huQ r z p hp hsupp hedges
        hr hz hterm hsame humem hrQ w R Z hpR first k A B hab hbne hmin
    · have hane : addLabel s u i r ≠ addLabel s u i (Q k).a := by
        intro he
        exact (Q k).ne (he.symm.trans (not_ne_iff.mp hbne))
      let Qr := fun k => reversePath (Q k)
      have hQr := reverse_packing Q hQ
      have hsQr : ∀ l, (Qr l).Strict := fun l => reverse_strict (Q l) (hstrict l)
      have huQr : u ∈ (Qr k₀).walk.support := by simpa [Qr,reversePath] using huQ
      have hwQr : w ∈ (Qr k).walk.support := by simpa [Qr,reversePath] using hwk
      have hrQr : ∀ l, r ∉ (Qr l).walk.support := by
        intro l hv; exact hrQ l (by simpa [Qr,reversePath] using hv)
      have firstQr : ∀ v ∈ R.support, ∀ l, v ∈ (Qr l).walk.support → v = w := by
        intro v hv l hvq; exact first v hv l (by simpa [Qr,reversePath] using hvq)
      have hminr : ∀ Q' : Fin m → G.SPath (addLabel s u i), IsPacking Q' →
          (∀ l, (Q' l).Strict) → (packingEdges Qr \ packingEdges P).ncard ≤
            (packingEdges Q' \ packingEdges P).ncard := by
        intro Q' hQ' hs
        simpa only [Qr,reverse_packing_edges] using hmin Q' hQ' hs
      obtain ⟨A,B,_,_,hab⟩ := cut_path (Qr k).walk (Qr k).isPath hwQr
      exact close_oriented u i hu P hP j Qr hQr hsQr k₀ huQr r z p hp hsupp hedges
        hr hz hterm hsame humem hrQr w R Z hpR firstQr k A B hab hane hminr
  · have hdisj : ∀ k, p.support.Disjoint (Q k).walk.support := by
      intro k v hv hvq
      exact hhit ⟨v,hv, k,hvq⟩
    have hne : s r ≠ s z := by
      intro he
      exact hdisj k₀ (hsame he).1 huQ
    let new : G.SPath s := ⟨r,z,p,hp,hr,hz,hne⟩
    apply replace_relabel Q hQ k₀ new (fun k _ => hdisj k)
    intro k hk
    exact add_good u i (Q k) (fun h => hQ k₀ k hk.symm huQ h)

/-- The exchange step. -/
theorem exchange [Finite V] [DecidableEq V] (G : SimpleGraph V) (s : V → Option ι) :
    ExchangeStatement G s := by
  classical
  intro m x y u i hxy hx hy hu P hP hsP j₀ hends huP hex
  have hxs : (s x).isSome := by simp [hx]
  have split_some : ∀ v, (splitLabel s x v).isSome ↔ (s v).isSome := by
    intro v
    unfold splitLabel
    split_ifs with hv
    · subst v; simp [hx]
    · simp
  have hPa : ∀ j, (s (P j).a).isSome := fun j => (split_some _).mp (P j).ha
  have hPb : ∀ j, (s (P j).b).isSome := fun j => (split_some _).mp (P j).hb
  have hPterm : ∀ j v, v ∈ (P j).walk.support → (s v).isSome →
      v = (P j).a ∨ v = (P j).b :=
    fun j v hv hs => hsP j v hv ((split_some v).mpr hs)
  have hlabels : s (P j₀).a = some i ∧ s (P j₀).b = some i := by
    rcases hends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,hx,hy]
  have hxP : x ∈ (P j₀).walk.support := by
    rcases hends with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact (congrArg (fun v => v ∈ (P j₀).walk.support) ha).mp (P j₀).walk.start_mem_support
    · exact (congrArg (fun v => v ∈ (P j₀).walk.support) hb).mp (P j₀).walk.end_mem_support
  have same_index : ∀ j, s (P j).a = s (P j).b → j = j₀ := by
    intro j he
    have hxj : x ∈ (P j).walk.support := by
      by_cases ha : (P j).a = x
      · exact (congrArg (fun v => v ∈ (P j).walk.support) ha).mp (P j).walk.start_mem_support
      by_cases hb : (P j).b = x
      · exact (congrArg (fun v => v ∈ (P j).walk.support) hb).mp (P j).walk.end_mem_support
      exact False.elim ((P j).ne (by simp [splitLabel,ha,hb,he]))
    by_contra hj
    exact hP j j₀ hj hxj hxP
  have u_index : ∀ j, u ∈ (P j).walk.support → j = j₀ := by
    intro j hj
    by_contra hne
    exact hP j j₀ hne hj huP
  obtain ⟨Q,hQ,hsQ,hmin⟩ := minimal_strict_packing (packingEdges P) hex
  by_cases hcontains : ∃ k₀, u ∈ (Q k₀).walk.support
  · obtain ⟨k₀,huQ⟩ := hcontains
    have huEndQ : u ∈ Set.range (endpoint Q) := by
      rcases hsQ k₀ u huQ (by simp [addLabel]) with h | h
      · exact ⟨(k₀,false), by simpa [endpoint] using h.symm⟩
      · exact ⟨(k₀,true), by simpa [endpoint] using h.symm⟩
    have huEndP : u ∉ Set.range (endpoint P) := by
      rintro ⟨⟨j,b⟩,he⟩
      cases b
      · have h := hPa j
        change (P j).a = u at he
        simp [he,hu] at h
      · have h := hPb j
        change (P j).b = u at he
        simp [he,hu] at h
    obtain ⟨⟨j,b⟩,hfree⟩ := exists_endpoint_not_endpoint P hP Q hQ u huEndQ huEndP
    have hsame : s (P j).a = s (P j).b →
        u ∈ (P j).walk.support ∧ s (P j).a = some i := by
      intro he
      have hj := same_index j he
      subst j
      exact ⟨huP,hlabels.1⟩
    have humem : u ∈ (P j).walk.support →
        s (P j).a = some i ∧ s (P j).b = some i := by
      intro h
      have hj := u_index j h
      subst j
      exact hlabels
    cases b
    · have hra : addLabel s u i (P j).a = s (P j).a :=
        Function.update_of_ne (by intro he; have h := hPa j; simp [he,hu] at h) _ _
      have hrQ : ∀ k, (P j).a ∉ (Q k).walk.support :=
        terminal_not_mem_of_not_endpoint Q hsQ (hra ▸ hPa j) hfree
      exact close_free_endpoint u i hu P hP j Q hQ hsQ k₀ huQ
        (P j).a (P j).b (P j).walk (P j).isPath
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hPa j) (hPb j) (hPterm j)
        hsame humem hrQ hmin
    · have hrb : addLabel s u i (P j).b = s (P j).b :=
        Function.update_of_ne (by intro he; have h := hPb j; simp [he,hu] at h) _ _
      have hrQ : ∀ k, (P j).b ∉ (Q k).walk.support :=
        terminal_not_mem_of_not_endpoint Q hsQ (hrb ▸ hPb j) hfree
      apply close_free_endpoint u i hu P hP j Q hQ hsQ k₀ huQ
        (P j).b (P j).a (P j).walk.reverse (P j).isPath.reverse
        (fun _ => by simp) (fun _ => by simp) (hPb j) (hPa j) ?_ ?_ ?_ hrQ hmin
      · intro v hv hs
        exact (hPterm j v (by simpa using hv) hs).symm
      · intro he
        obtain ⟨hmem,hlabel⟩ := hsame he.symm
        exact ⟨by simpa using hmem, he ▸ hlabel⟩
      · intro hmem
        exact (humem (by simpa using hmem)).symm
  · have hg : ∀ k, (s (Q k).a).isSome ∧ (s (Q k).b).isSome ∧ s (Q k).a ≠ s (Q k).b :=
      fun k => add_good u i (Q k) (fun h => hcontains ⟨k,h⟩)
    exact ⟨fun k => ⟨(Q k).a,(Q k).b,(Q k).walk,(Q k).isPath,
      (hg k).1,(hg k).2.1,(hg k).2.2⟩, hQ⟩

end Mader

/-- The exchange step, in the form used in `Mader/Descent.lean`. -/
theorem exchange [Finite V] [DecidableEq V] (G : SimpleGraph V) (s : V → Option ι) :
    ExchangeStatement G s := Mader.exchange G s
end SimpleGraph
