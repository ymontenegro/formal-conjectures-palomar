/-
Copyright 2026 Yerko Montenegro. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import LovaszPathRemoval.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# Induced non-separating paths in 3-connected graphs

In a `3`-connected graph `G`, any two vertices `x` and `y` are joined by an induced path `P` such
that `G - V(P)` is connected and has at least two vertices.

## Proof

Among all pairs `(P, C)` of an induced `x`–`y` path `P` and a component `C` of `G - V(P)`, choose
one with `|C|` maximal (`compCard`). Suppose that `G - V(P)` has another component `D`.

* Maximality (`not_mem_att_of_max`): if a component `D ≠ C` attaches to `P` at positions `s < r`,
  then `C` does not attach to `P` strictly between `s` and `r`. Otherwise a shortest `x`–`y` path
  that avoids `C` and the part of `P` strictly between `s` and `r` (it exists: follow `P` to `s`,
  cross `D`, follow `P` from `r`) is induced and leaves a component strictly larger than `C`.
* Separation (`false_of_max`): let `a` and `b` be the first and last attachments of `D`, let `lo`
  be the last attachment of `C` at or before `a`, and let `hi` be the first attachment of `C` at
  or after `b`. A missing bound imposes no restriction and contributes no vertex to the cut.
  The vertices of `P` strictly between `lo` and `hi`, together with the components
  of `G - V(P)` that attach only to `P[lo, hi]`, form a set that contains `D`, misses `C`, and has
  no neighbour outside it except `P(lo)` and `P(hi)`. So at most two vertices separate `D` from
  `C`, which contradicts `3`-connectivity.

`RIn` expresses reachability inside a vertex set by reflexive-transitive closure.
`exists_induced_path` converts such a connection into a shortest path inside the set.
-/

public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- `RIn G A u v`: `v` is reached from `u` by steps along edges of `G` between vertices of `A`. -/
def RIn (G : SimpleGraph V) (A : Set V) : V → V → Prop :=
  ReflTransGen fun a b => a ∈ A ∧ b ∈ A ∧ G.Adj a b

namespace RIn

variable {A B : Set V} {u v w : V}

theorem rfl' : RIn G A u u := ReflTransGen.refl

theorem single (ha : u ∈ A) (hb : v ∈ A) (h : G.Adj u v) : RIn G A u v :=
  ReflTransGen.single ⟨ha, hb, h⟩

theorem trans (h₁ : RIn G A u v) (h₂ : RIn G A v w) : RIn G A u w :=
  ReflTransGen.trans h₁ h₂

theorem symm (h : RIn G A u v) : RIn G A v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

theorem tail (h : RIn G A u v) (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) : RIn G A u w :=
  ReflTransGen.tail h ⟨hv, hw, hvw⟩

theorem eq_or_mem (h : RIn G A u v) : v = u ∨ v ∈ A := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ => exact Or.inr hbc.2.1

theorem mem_of_mem (h : RIn G A u v) (hu : u ∈ A) : v ∈ A :=
  (h.eq_or_mem).elim (fun e => e ▸ hu) id

/-- A set that is closed under steps inside `A` contains everything reached from its members. -/
theorem closed (W : Set V) (hW : ∀ a ∈ W, ∀ b, a ∈ A → b ∈ A → G.Adj a b → b ∈ W)
    (hu : u ∈ W) (h : RIn G A u v) : v ∈ W := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hW _ ih _ hbc.1 hbc.2.1 hbc.2.2

theorem mono_of (h : RIn G A u v) (hB : ∀ w, RIn G A u w → w ∈ B) : RIn G B u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact ReflTransGen.tail ih ⟨hB b hab, hB c (ReflTransGen.tail hab hbc), hbc.2.2⟩

end RIn

/-! ### Reachability and connectivity -/

theorem rIn_of_connected {A : Set V} (h : (G.induce A).Connected) {u v : V} (hu : u ∈ A)
    (hv : v ∈ A) : RIn G A u v := by
  obtain ⟨p⟩ := h.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  suffices ∀ (a b : A) (_ : (G.induce A).Walk a b), RIn G A a b from this _ _ p
  intro a b p
  induction p with
  | nil => exact RIn.rfl'
  | cons h _ ih => exact ReflTransGen.head ⟨Subtype.prop _, Subtype.prop _, h⟩ ih

theorem connected_of_rIn {A : Set V} (hne : A.Nonempty)
    (h : ∀ u ∈ A, ∀ v ∈ A, RIn G A u v) : (G.induce A).Connected := by
  have key : ∀ u v, RIn G A u v → ∀ (hu : u ∈ A) (hv : v ∈ A),
      (G.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl => intro _ _; exact Reachable.refl _
    | @tail b c _ hbc ih =>
      intro hu hc
      have hadj : (G.induce A).Adj ⟨b, hbc.1⟩ ⟨c, hc⟩ := hbc.2.2
      exact (ih hu hbc.1).trans hadj.reachable
  obtain ⟨a, ha⟩ := hne
  have : Nonempty A := ⟨⟨a, ha⟩⟩
  exact ⟨fun u v => key _ _ (h _ u.2 _ v.2) u.2 v.2⟩

section Fintype

variable [Fintype V]

theorem isKConnected_rIn {k : ℕ} (hG : G.IsKConnected k) {T : Finset V} (hT : T.card < k)
    {u v : V} (hu : u ∉ T) (hv : v ∉ T) : RIn G (↑T : Set V)ᶜ u v :=
  rIn_of_connected (hG.2 T hT) (by simpa using hu) (by simpa using hv)

/-- In a `3`-connected graph, a vertex has at least three neighbours. -/
theorem three_le_card_of_nbrs (hG : G.IsKConnected 3) {v : V} {T : Finset V} (hv : v ∉ T)
    (hN : ∀ w, G.Adj v w → w ∈ T) : 3 ≤ T.card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hcard : (insert v T).card < Fintype.card V := by
    have := Finset.card_insert_le v T
    have := hG.1
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ insert v T := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  rw [Finset.mem_insert, not_or] at hz
  have hr := isKConnected_rIn hG hlt hv hz.2
  have : z ∈ ({v} : Set V) := by
    refine RIn.closed {v} (fun a ha b _ hb hab => ?_) rfl hr
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact absurd (hN b hab) (by simpa using hb)
  exact hz.1 this

end Fintype

/-! ### Paths -/

section Paths

variable {x y : V}

theorem getVert_inj {P : G.Walk x y} (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length)
    (hj : j ≤ P.length) (h : P.getVert i = P.getVert j) : i = j :=
  hP.getVert_injOn (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr hj) h

/-- On an induced path, two vertices are adjacent only if they are consecutive. -/
theorem adj_getVert_index {P : G.Walk x y} (hP : P.IsPath) (hI : P.toSubgraph.IsInduced)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) (h : G.Adj (P.getVert i) (P.getVert j)) :
    i + 1 = j ∨ j + 1 = i := by
  have h' := hI (P.mem_verts_toSubgraph.mpr (P.getVert_mem_support i))
    (P.mem_verts_toSubgraph.mpr (P.getVert_mem_support j)) h
  obtain ⟨k, hk, hkl⟩ := (Walk.toSubgraph_adj_iff P).mp h'
  rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := getVert_inj hP (by omega) hi h1
    have e2 := getVert_inj hP (by omega) hj h2
    left; omega
  · have e1 := getVert_inj hP (by omega) hj h1
    have e2 := getVert_inj hP (by omega) hi h2
    right; omega

theorem exists_walk_of_rIn {A : Set V} (hx : x ∈ A) (h : RIn G A x y) :
    ∃ W : G.Walk x y, ∀ v ∈ W.support, v ∈ A := by
  induction h with
  | refl => exact ⟨Walk.nil, by simp [hx]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W.concat hbc.2.2, fun v hv => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hW v hv
    · exact hbc.2.1

/-- A shortest `x`–`y` walk inside `A` is an induced path. -/
theorem exists_induced_path {A : Set V} (hx : x ∈ A) (h : RIn G A x y) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧ ∀ v ∈ P.support, v ∈ A := by
  classical
  have hex : ∃ n, ∃ W : G.Walk x y, (∀ v ∈ W.support, v ∈ A) ∧ W.length = n := by
    obtain ⟨W, hW⟩ := exists_walk_of_rIn hx h
    exact ⟨_, W, hW, rfl⟩
  obtain ⟨W, hWA, hWl⟩ := Nat.find_spec hex
  have hmin : ∀ W' : G.Walk x y, (∀ v ∈ W'.support, v ∈ A) → Nat.find hex ≤ W'.length :=
    fun W' hW' => Nat.find_min' hex ⟨W', hW', rfl⟩
  have hPA : ∀ v ∈ W.bypass.support, v ∈ A :=
    fun v hv => hWA v (W.support_bypass_subset_support hv)
  have hPl : W.bypass.length = Nat.find hex :=
    le_antisymm (hWl ▸ W.length_bypass_le_length) (hmin _ hPA)
  refine ⟨W.bypass, W.bypass_isPath, ?_, hPA⟩
  set P := W.bypass
  have key : ∀ i j, i ≤ P.length → j ≤ P.length → i < j →
      G.Adj (P.getVert i) (P.getVert j) → j = i + 1 := by
    intro i j hi hj hij hadj
    by_contra hne
    let W' : G.Walk x y := (P.take i).append (Walk.cons hadj (P.drop j))
    have hW'A : ∀ v ∈ W'.support, v ∈ A := by
      intro v hv
      rw [Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv
      · rw [Walk.support_take] at hv
        exact hPA v (List.mem_of_mem_take hv)
      · rw [Walk.support_cons] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hPA _ (P.getVert_mem_support i)
        · rw [Walk.drop_support_eq_support_drop_min] at hv
          exact hPA v (List.mem_of_mem_drop hv)
    have hlen : W'.length = i + 1 + (P.length - j) := by
      simp only [W', Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length]
      omega
    have := hmin W' hW'A
    omega
  intro u hu v hv huv
  rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hu hv
  obtain ⟨i, rfl, hi⟩ := hu
  obtain ⟨j, rfl, hj⟩ := hv
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain rfl := key i j hi hj hij huv
    exact P.toSubgraph_adj_getVert (by omega)
  · exact (huv.ne rfl).elim
  · obtain rfl := key j i hj hi hij huv.symm
    exact (P.toSubgraph_adj_getVert (by omega)).symm

end Paths

/-! ### The extremal argument -/

section Extremal

variable {x y : V}

/-- The positions on `P` where the component of `G - V(P)` reached from `u` attaches. -/
def att (P : G.Walk x y) (u : V) : Set ℕ :=
  {i | i ≤ P.length ∧ ∃ w, RIn G {v | v ∉ P.support} u w ∧ G.Adj w (P.getVert i)}

/-- The number of vertices of the component of `G - V(P)` that contains `c`. -/
noncomputable def compCard (P : G.Walk x y) (c : V) : ℕ :=
  {v | RIn G {v | v ∉ P.support} c v}.ncard

theorem not_rIn_of_mem_support {P : G.Walk x y} {c v : V} (hc : c ∉ P.support)
    (hv : v ∈ P.support) : ¬RIn G {v | v ∉ P.support} c v := fun h =>
  h.eq_or_mem.elim (fun e => hc (e ▸ hv)) (fun h' => h' hv)

variable [Fintype V]

/-- An induced path of a `3`-connected graph leaves at least two vertices outside it. -/
theorem false_of_cover (hG : G.IsKConnected 3) {P : G.Walk x y} (hP : P.IsPath)
    (hI : P.toSubgraph.IsInduced) (R : Finset V) (hR : R.card ≤ 1)
    (hRP : ∀ v ∈ R, v ∉ P.support) (hcov : ∀ v, v ∉ P.support → v ∈ R) : False := by
  classical
  let T : Finset V := if P.length = 0 then R else insert (P.getVert 1) R
  have hT : T.card ≤ 2 := by
    by_cases h0 : P.length = 0
    · simp only [T, h0, ite_true]; omega
    · simp only [T, h0, ite_false]; have := Finset.card_insert_le (P.getVert 1) R; omega
  have hxT : x ∉ T := by
    intro hx
    by_cases h0 : P.length = 0
    · simp only [T, h0, ite_true] at hx; exact hRP x hx P.start_mem_support
    · simp only [T, h0, ite_false, Finset.mem_insert] at hx
      rcases hx with hx | hx
      · have h01 : P.getVert 0 = P.getVert 1 := by rw [Walk.getVert_zero]; exact hx
        have := getVert_inj hP (by omega) (by omega) h01
        omega
      · exact hRP x hx P.start_mem_support
  have hN : ∀ w, G.Adj x w → w ∈ T := by
    intro w hw
    by_cases hwP : w ∈ P.support
    · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
      have hw' : G.Adj (P.getVert 0) (P.getVert j) := by rw [Walk.getVert_zero]; exact hw
      rcases adj_getVert_index hP hI (Nat.zero_le _) hj hw' with h | h
      · have h0 : P.length ≠ 0 := by omega
        obtain rfl : j = 1 := by omega
        simp only [T, h0, ite_false, Finset.mem_insert, true_or]
      · omega
    · have := hcov w hwP
      by_cases h0 : P.length = 0
      · simpa [T, h0] using this
      · simp only [T, h0, ite_false, Finset.mem_insert]; exact Or.inr this
  have := three_le_card_of_nbrs hG hxT hN
  omega

/-- **Maximality.** If `(P, C)` maximises `|C|` and another component of `G - V(P)` attaches to
`P` at positions `s < r`, then `C` does not attach to `P` strictly between `s` and `r`. -/
theorem not_mem_att_of_max {P : G.Walk x y} (hP : P.IsPath) {c : V} (hc : c ∉ P.support)
    (hmax : ∀ P' : G.Walk x y, P'.IsPath → P'.toSubgraph.IsInduced → c ∉ P'.support →
      compCard P' c ≤ compCard P c)
    {u : V} (hu : u ∉ P.support) (hcu : ¬RIn G {v | v ∉ P.support} c u) {s i r : ℕ}
    (hs : s ∈ att P u) (hr : r ∈ att P u) (hsi : s < i) (hir : i < r) : i ∉ att P c := by
  rintro ⟨-, wi, hwi, hwia⟩
  obtain ⟨hsl, ws, hws, hwsa⟩ := hs
  obtain ⟨hrl, wr, hwr, hwra⟩ := hr
  let A : Set V := {v | v ∉ P.support}
  let U : Set V := {v | ¬RIn G A c v ∧ ∀ j, s < j → j < r → v ≠ P.getVert j}
  have hPU : ∀ t, t ≤ P.length → (t ≤ s ∨ r ≤ t) → P.getVert t ∈ U := by
    intro t ht hst
    refine ⟨not_rIn_of_mem_support hc (P.getVert_mem_support t), fun j hj1 hj2 he => ?_⟩
    have := getVert_inj hP ht (by omega) he
    omega
  have hAU : ∀ z, RIn G A u z → z ∈ U := by
    intro z hz
    have hzA : z ∈ A := hz.mem_of_mem hu
    exact ⟨fun h => hcu (h.trans hz.symm), fun j _ _ he => hzA (he ▸ P.getVert_mem_support j)⟩
  have hx : x ∈ U := by
    have := hPU 0 (Nat.zero_le _) (Or.inl (Nat.zero_le _))
    rwa [Walk.getVert_zero] at this
  have h1 : ∀ t, t ≤ s → RIn G U x (P.getVert t) := by
    intro t ht
    induction t with
    | zero => rw [Walk.getVert_zero]; exact RIn.rfl'
    | succ t ih =>
      exact (ih (by omega)).tail (hPU t (by omega) (Or.inl (by omega)))
        (hPU (t + 1) (by omega) (Or.inl ht)) (P.adj_getVert_succ (by omega))
  have h2 : ∀ t, r ≤ t → t ≤ P.length → RIn G U (P.getVert r) (P.getVert t) := by
    intro t hrt htl
    induction t, hrt using Nat.le_induction with
    | base => exact RIn.rfl'
    | succ t hrt ih =>
      exact (ih (by omega)).tail (hPU t (by omega) (Or.inr hrt))
        (hPU (t + 1) htl (Or.inr (by omega))) (P.adj_getVert_succ (by omega))
  have hwsr : RIn G U ws wr := (hws.symm.trans hwr).mono_of fun z hz => hAU z (hws.trans hz)
  have hxy : RIn G U x y := by
    have e := h2 P.length hrl le_rfl
    rw [Walk.getVert_length] at e
    exact (h1 s le_rfl).trans <|
      (RIn.single (hPU s hsl (Or.inl le_rfl)) (hAU ws hws) hwsa.symm).trans <|
      hwsr.trans <| (RIn.single (hAU wr hwr) (hPU r hrl (Or.inr le_rfl)) hwra).trans e
  obtain ⟨P', hP', hI', hP'U⟩ := exists_induced_path hx hxy
  have hcP' : c ∉ P'.support := fun h => (hP'U c h).1 RIn.rfl'
  have hle := hmax P' hP' hI' hcP'
  have hsub : ∀ z, RIn G A c z → z ∈ {v | v ∉ P'.support} :=
    fun z hz hzP' => (hP'U z hzP').1 hz
  have hlt : compCard P c < compCard P' c := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine (Set.ssubset_iff_of_subset fun z hz => RIn.mono_of hz hsub).mpr
      ⟨P.getVert i, ?_, not_rIn_of_mem_support hc (P.getVert_mem_support i)⟩
    exact (RIn.mono_of hwi hsub).tail (hsub wi hwi)
      (fun h => (hP'U _ h).2 i hsi hir rfl) hwia
  omega

/-- **Separation.** If `(P, C)` maximises `|C|`, then `G - V(P)` has no other component. -/
theorem false_of_max (hG : G.IsKConnected 3) {P : G.Walk x y} (hP : P.IsPath)
    (hI : P.toSubgraph.IsInduced) {c : V} (hc : c ∉ P.support)
    (hmax : ∀ P' : G.Walk x y, P'.IsPath → P'.toSubgraph.IsInduced → c ∉ P'.support →
      compCard P' c ≤ compCard P c)
    {d : V} (hd : d ∉ P.support) (hcd : ¬RIn G {v | v ∉ P.support} c d) : False := by
  classical
  let A : Set V := {v | v ∉ P.support}
  have hattself : ∀ w t, t ≤ P.length → G.Adj w (P.getVert t) → t ∈ att P w :=
    fun w t ht hadj => ⟨ht, w, RIn.rfl', hadj⟩
  -- the component of `d` attaches to `P`
  have hne : ∃ t, t ∈ att P d := by
    by_contra hnone
    have hr := isKConnected_rIn hG (T := ∅) (by simp) (Finset.notMem_empty d)
      (Finset.notMem_empty c)
    have : c ∈ {v | RIn G A d v} := by
      refine RIn.closed _ (fun a ha b _ _ hab => ?_) RIn.rfl' hr
      by_cases hb : b ∈ P.support
      · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hb
        exact (hnone ⟨t, ht, a, ha, hab⟩).elim
      · exact RIn.tail ha (RIn.mem_of_mem ha hd) hb hab
    exact hcd (RIn.symm this)
  -- its first and last attachments
  let a := Nat.find hne
  have ha : a ∈ att P d := Nat.find_spec hne
  have ha_min : ∀ t ∈ att P d, a ≤ t := fun t ht => Nat.find_min' hne ht
  let b := Nat.findGreatest (fun t => t ∈ att P d) P.length
  have hb : b ∈ att P d := Nat.findGreatest_spec (P := fun t => t ∈ att P d) ha.1 ha
  have hb_max : ∀ t ∈ att P d, t ≤ b := fun t ht => Nat.le_findGreatest ht.1 ht
  -- `C` does not attach strictly between `a` and `b`
  have hmid : ∀ i ∈ att P c, i ≤ a ∨ b ≤ i := by
    intro i hi
    rcases le_or_gt i a with h | h
    · exact Or.inl h
    rcases le_or_gt b i with h' | h'
    · exact Or.inr h'
    exact (not_mem_att_of_max hP hc hmax hd hcd ha hb h h' hi).elim
  -- the last attachment of `C` at or before `a`, and the first one at or after `b`
  let E : Set ℕ := {i | i ∈ att P c ∧ ((i ≤ a ∧ ∀ i' ∈ att P c, i' ≤ a → i' ≤ i) ∨
    (b ≤ i ∧ ∀ i' ∈ att P c, b ≤ i' → i ≤ i'))}
  let S : Finset V := ((Finset.range (P.length + 1)).filter (· ∈ E)).image P.getVert
  have hS : ∀ i ∈ E, P.getVert i ∈ S := by
    intro i hi
    have hil : i ≤ P.length := hi.1.1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩,
      rfl⟩
  have hSsupp : ∀ v ∈ S, v ∈ P.support := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact P.getVert_mem_support i
  have hScard : S.card ≤ 2 := by
    let F1 := (Finset.range (P.length + 1)).filter
      (fun i => i ∈ att P c ∧ i ≤ a ∧ ∀ i' ∈ att P c, i' ≤ a → i' ≤ i)
    let F2 := (Finset.range (P.length + 1)).filter
      (fun i => i ∈ att P c ∧ b ≤ i ∧ ∀ i' ∈ att P c, b ≤ i' → i ≤ i')
    have h1 : F1.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      simp only [F1, Finset.mem_filter] at hi hj
      exact le_antisymm (hj.2.2.2 i hi.2.1 hi.2.2.1) (hi.2.2.2 j hj.2.1 hj.2.2.1)
    have h2 : F2.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      simp only [F2, Finset.mem_filter] at hi hj
      exact le_antisymm (hi.2.2.2 j hj.2.1 hj.2.2.1) (hj.2.2.2 i hi.2.1 hi.2.2.1)
    have hsub : (Finset.range (P.length + 1)).filter (· ∈ E) ⊆ F1 ∪ F2 := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hir, hiE, hiE'⟩ := hi
      rw [Finset.mem_union]
      rcases hiE' with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hir, hiE, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hir, hiE, h⟩)
    calc S.card ≤ ((Finset.range (P.length + 1)).filter (· ∈ E)).card := Finset.card_image_le
      _ ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
      _ ≤ F1.card + F2.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  -- strict and closed gap conditions
  let inGap : ℕ → Prop := fun t =>
    (∀ i ∈ att P c, i ≤ a → i < t) ∧ (∀ i ∈ att P c, b ≤ i → t < i)
  let inCGap : ℕ → Prop := fun t =>
    (∀ i ∈ att P c, i ≤ a → i ≤ t) ∧ (∀ i ∈ att P c, b ≤ i → t ≤ i)
  have hlo : ∀ t, (∀ i ∈ att P c, i ≤ a → i ≤ t) → P.getVert t ∉ S →
      ∀ i ∈ att P c, i ≤ a → i < t := by
    intro t hle htS i hi hia
    rcases (hle i hi hia).lt_or_eq with h | rfl
    · exact h
    · exact (htS (hS i ⟨hi, Or.inl ⟨hia, hle⟩⟩)).elim
  have hhi : ∀ t, (∀ i ∈ att P c, b ≤ i → t ≤ i) → P.getVert t ∉ S →
      ∀ i ∈ att P c, b ≤ i → t < i := by
    intro t hle htS i hi hib
    rcases (hle i hi hib).lt_or_eq with h | rfl
    · exact h
    · exact (htS (hS t ⟨hi, Or.inr ⟨hib, hle⟩⟩)).elim
  -- the side of `D`
  let W : Set V := {v | ¬RIn G A c v ∧ v ∉ S ∧
    ((∃ t, t ≤ P.length ∧ v = P.getVert t ∧ inGap t) ∨ (v ∉ P.support ∧ ∀ t ∈ att P v, inCGap t))}
  have hclosed : ∀ v ∈ W, ∀ w, v ∈ (↑S : Set V)ᶜ → w ∈ (↑S : Set V)ᶜ → G.Adj v w → w ∈ W := by
    rintro v ⟨hcv, hvS, hv⟩ w _ hwS hvw
    have hwS' : w ∉ S := by simpa using hwS
    rcases hv with ⟨t, htl, rfl, hgap⟩ | ⟨hvP, hvatt⟩
    · by_cases hwP : w ∈ P.support
      · obtain ⟨t', rfl, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
        refine ⟨not_rIn_of_mem_support hc hwP, hwS', Or.inl ⟨t', ht', rfl, ?_⟩⟩
        rcases adj_getVert_index hP hI htl ht' hvw with h | h
        · refine ⟨fun i hi hia => ?_, hhi t' (fun i hi hib => ?_) hwS'⟩
          · have := hgap.1 i hi hia; omega
          · have := hgap.2 i hi hib; omega
        · refine ⟨hlo t' (fun i hi hia => ?_) hwS', fun i hi hib => ?_⟩
          · have := hgap.1 i hi hia; omega
          · have := hgap.2 i hi hib; omega
      · by_cases hcw : RIn G A c w
        · have htc : t ∈ att P c := ⟨htl, w, hcw, hvw.symm⟩
          rcases hmid t htc with h | h
          · exact absurd (hgap.1 t htc h) (lt_irrefl _)
          · exact absurd (hgap.2 t htc h) (lt_irrefl _)
        · have htw : t ∈ att P w := hattself w t htl hvw.symm
          refine ⟨hcw, hwS', Or.inr ⟨hwP, fun t' ht' => ⟨fun i hi hia => ?_, fun i hi hib => ?_⟩⟩⟩
          · by_contra hlt
            rw [not_le] at hlt
            exact not_mem_att_of_max hP hc hmax hwP hcw ht' htw hlt (hgap.1 i hi hia) hi
          · by_contra hlt
            rw [not_le] at hlt
            exact not_mem_att_of_max hP hc hmax hwP hcw htw ht' (hgap.2 i hi hib) hlt hi
    · by_cases hwP : w ∈ P.support
      · obtain ⟨t', rfl, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
        have hcg := hvatt t' (hattself v t' ht' hvw)
        exact ⟨not_rIn_of_mem_support hc hwP, hwS',
          Or.inl ⟨t', ht', rfl, hlo t' hcg.1 hwS', hhi t' hcg.2 hwS'⟩⟩
      · have hvw' : RIn G A v w := RIn.single hvP hwP hvw
        refine ⟨fun h => hcv (h.trans hvw'.symm), hwS', Or.inr ⟨hwP, fun t ht => hvatt t ?_⟩⟩
        obtain ⟨htl, z, hz, hza⟩ := ht
        exact ⟨htl, z, hvw'.trans hz, hza⟩
  have hdW : d ∈ W := ⟨hcd, fun h => hd (hSsupp d h), Or.inr ⟨hd, fun t ht =>
    ⟨fun _ _ hia => hia.trans (ha_min t ht), fun _ _ hib => (hb_max t ht).trans hib⟩⟩⟩
  have hr := isKConnected_rIn hG (T := S) (by omega) (fun h => hd (hSsupp d h))
    (fun h => hc (hSsupp c h))
  exact (RIn.closed W hclosed hdW hr).1 RIn.rfl'

/-- **Induced non-separating paths.** In a `3`-connected graph any two vertices are joined by an
induced path whose removal leaves a connected graph with at least two vertices. -/
theorem exists_induced_path_isKConnected_one [DecidableEq V] (hG : G.IsKConnected 3) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      (G.induce {v | v ∉ P.support}).IsKConnected 1 := by
  classical
  have hxy : RIn G (↑(∅ : Finset V))ᶜ x y := isKConnected_rIn hG (by simp) (by simp) (by simp)
  obtain ⟨P0, hP0, hI0, -⟩ := exists_induced_path (by simp) hxy
  obtain ⟨c0, hc0⟩ : ∃ c, c ∉ P0.support := by
    by_contra h
    exact false_of_cover hG hP0 hI0 ∅ (by simp) (by simp) fun v hv => (h ⟨v, hv⟩).elim
  let good : ℕ → Prop := fun n => ∃ (P : G.Walk x y) (c : V),
    P.IsPath ∧ P.toSubgraph.IsInduced ∧ c ∉ P.support ∧ compCard P c = n
  have hbound : ∀ (P : G.Walk x y) (c : V), compCard P c ≤ Fintype.card V := by
    intro P c
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  obtain ⟨P, c, hP, hI, hc, hcN⟩ :=
    Nat.findGreatest_spec (P := good) (hbound P0 c0) ⟨P0, c0, hP0, hI0, hc0, rfl⟩
  have hmax : ∀ P' : G.Walk x y, P'.IsPath → P'.toSubgraph.IsInduced → c ∉ P'.support →
      compCard P' c ≤ compCard P c := by
    intro P' h1 h2 h3
    rw [hcN]
    exact Nat.le_findGreatest (hbound P' c) ⟨P', c, h1, h2, h3, rfl⟩
  have hall : ∀ d, d ∉ P.support → RIn G {v | v ∉ P.support} c d := by
    intro d hd
    by_contra hcd
    exact false_of_max hG hP hI hc hmax hd hcd
  refine ⟨P, hP, hI, ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd, hdc⟩ : ∃ d, d ∉ P.support ∧ d ≠ c := by
      by_contra h
      refine false_of_cover hG hP hI {c} (by simp) (by simpa using hc) fun v hv => ?_
      rw [Finset.mem_singleton]
      by_contra hvc
      exact h ⟨v, hv, hvc⟩
    exact Fintype.one_lt_card_iff.mpr ⟨⟨c, hc⟩, ⟨d, hd⟩, fun h => hdc (congrArg Subtype.val h).symm⟩
  · intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [Finset.coe_empty, Set.compl_empty]
    exact (induceUnivIso _).connected_iff.mpr
      (connected_of_rIn ⟨c, hc⟩ fun u hu v hv => (hall u hu).symm.trans (hall v hv))

end Extremal

end LovaszPathRemoval
