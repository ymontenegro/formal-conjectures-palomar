/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.RegularBasic

/-!
# Regular bipartite digraphs with at most one end

In a connected `d`-regular bipartite multigraph that is finite or one-ended, directed from one side
to the other, every finite cut has a finite side. Counting edges on that side shows that every
perfect matching meets every nonempty finite dicut.
-/

@[expose] public section

namespace InfiniteLucchesiYounger

/-! ### Counting -/

lemma encard_preimage {E X : Type} (S : Set E) (f : E → X) (k : ℕ) (s : Finset X)
    (h : ∀ x ∈ s, (S ∩ f ⁻¹' {x}).encard = k) :
    (S ∩ f ⁻¹' (s : Set X)).encard = ((k * s.card : ℕ) : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have e : S ∩ f ⁻¹' ((insert a s : Finset X) : Set X)
        = (S ∩ f ⁻¹' {a}) ∪ (S ∩ f ⁻¹' (s : Set X)) := by
      ext e; simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_union, Set.mem_singleton_iff]; tauto
    have hd : Disjoint (S ∩ f ⁻¹' {a}) (S ∩ f ⁻¹' (s : Set X)) := by
      rw [Set.disjoint_left]
      rintro e ⟨_, h1⟩ ⟨_, h2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1
      exact ha (by simpa [h1] using h2)
    rw [e, Set.encard_union_eq hd, h a (by simp), ih fun x hx => h x (by simp [hx]),
      Finset.card_insert_of_notMem ha]
    push_cast; ring

/-! ### Perfect matchings: Hall, Cantor–Bernstein and induction -/

/-- `S` has exactly `k` edges at each vertex of both sides. -/
def Reg {E X Y : Type} (t : E → X) (h : E → Y) (S : Set E) (k : ℕ) : Prop :=
  (∀ x, (S ∩ t ⁻¹' {x}).encard = k) ∧ ∀ y, (S ∩ h ⁻¹' {y}).encard = k

lemma Reg.half {E X Y : Type} {t : E → X} {h : E → Y} {S : Set E} {k : ℕ} (hk : 0 < k)
    (hS : Reg t h S k) :
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, ∃ e ∈ S, t e = x ∧ h e = f x := by
  classical
  have fin : ∀ x, (S ∩ t ⁻¹' {x}).Finite := fun x =>
    Set.finite_of_encard_eq_coe (hS.1 x)
  let N : X → Finset Y := fun x => (fin x).toFinset.image h
  obtain ⟨f, hf, hN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 (by
    intro s
    have h1 := encard_preimage S t k s fun x _ => hS.1 x
    have h2 := encard_preimage S h k (s.biUnion N) fun y _ => hS.2 y
    have h3 : S ∩ t ⁻¹' (s : Set X) ⊆ S ∩ h ⁻¹' ((s.biUnion N : Finset Y) : Set Y) := by
      rintro e ⟨heS, he⟩
      refine ⟨heS, ?_⟩
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion, N, Finset.mem_image,
        Set.Finite.mem_toFinset]
      exact ⟨t e, he, e, ⟨heS, rfl⟩, rfl⟩
    have h4 := Set.encard_le_encard h3
    rw [h1, h2] at h4
    exact Nat.le_of_mul_le_mul_left (by exact_mod_cast h4) hk)
  refine ⟨f, hf, fun x => ?_⟩
  have := hN x
  simp only [N, Finset.mem_image, Set.Finite.mem_toFinset] at this
  obtain ⟨e, ⟨heS, het⟩, hef⟩ := this
  exact ⟨e, heS, het, hef⟩

lemma Reg.exists_matching {E X Y : Type} {t : E → X} {h : E → Y} {S : Set E} {k : ℕ}
    (hk : 0 < k) (hS : Reg t h S k) : ∃ P ⊆ S, Reg t h P 1 := by
  obtain ⟨f, hf, hf'⟩ := hS.half hk
  obtain ⟨g, hg, hg'⟩ := Reg.half (t := h) (h := t) hk ⟨hS.2, hS.1⟩
  obtain ⟨b, hb, hb'⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun x y => ∃ e ∈ S, t e = x ∧ h e = y) hf'
    (fun y => by obtain ⟨e, he, h1, h2⟩ := hg' y; exact ⟨e, he, h2, h1⟩)
  choose m hmS hmt hmh using hb'
  refine ⟨Set.range m, by rintro _ ⟨x, rfl⟩; exact hmS x, fun x => ?_, fun y => ?_⟩
  · rw [Nat.cast_one, Set.encard_eq_one]
    refine ⟨m x, ?_⟩
    ext e
    constructor
    · rintro ⟨⟨x', rfl⟩, hx⟩
      have : x' = x := by simpa [hmt] using hx
      simp [this]
    · rintro rfl
      exact ⟨⟨x, rfl⟩, hmt x⟩
  · rw [Nat.cast_one, Set.encard_eq_one]
    obtain ⟨x, rfl⟩ := hb.2 y
    refine ⟨m x, ?_⟩
    ext e
    constructor
    · rintro ⟨⟨x', rfl⟩, hx⟩
      have : x' = x := hb.1 (by simpa [hmh] using hx)
      simp [this]
    · rintro rfl
      exact ⟨⟨x, rfl⟩, hmh x⟩

lemma encard_sdiff_aux {E : Type} {S P F : Set E} {k : ℕ} (hPS : P ⊆ S)
    (h1 : (S ∩ F).encard = ((k + 1 : ℕ) : ℕ∞)) (h2 : (P ∩ F).encard = ((1 : ℕ) : ℕ∞)) :
    ((S \ P) ∩ F).encard = k := by
  have e : S ∩ F = ((S \ P) ∩ F) ∪ (P ∩ F) := by
    ext x; have := @hPS x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hd : Disjoint ((S \ P) ∩ F) (P ∩ F) := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, h⟩, _⟩ ⟨h', _⟩; exact h h'
  rw [e, Set.encard_union_eq hd, h2] at h1
  push_cast at h1
  exact (ENat.add_left_injective_of_ne_top (by simp)) h1

lemma Reg.decompose {E X Y : Type} {t : E → X} {h : E → Y} (k : ℕ) : ∀ {S : Set E},
    Reg t h S k → ∃ M : Fin k → Set E, (∀ i, Reg t h (M i) 1) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧ ⋃ i, M i = S := by
  induction k with
  | zero =>
    intro S hS
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [Set.iUnion_of_empty, eq_comm, Set.eq_empty_iff_forall_notMem]
    intro e he
    have := hS.1 (t e)
    rw [Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at this
    exact this e ⟨he, rfl⟩
  | succ k ih =>
    intro S hS
    obtain ⟨P, hPS, hP⟩ := hS.exists_matching k.succ_pos
    obtain ⟨M, hM, hdis, hU⟩ := ih (S := S \ P)
      ⟨fun x => encard_sdiff_aux hPS (hS.1 x) (hP.1 x),
        fun y => encard_sdiff_aux hPS (hS.2 y) (hP.2 y)⟩
    have hPM : ∀ i, Disjoint P (M i) := fun i =>
      Set.disjoint_sdiff_right.mono_right (hU ▸ Set.subset_iUnion M i)
    refine ⟨Fin.cons P M, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hP
      · simpa using hM j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using hPM j
      · intro _; simpa using (hPM i).symm
      · intro h; simpa using hdis (fun e => h (by rw [e]))
    · ext e
      have he : e ∈ ⋃ i, M i ↔ e ∈ S \ P := by rw [hU]
      simp only [Set.mem_iUnion, Set.mem_sdiff] at he
      simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, he]
      have := @hPS e
      tauto

/-! ### One end: every finite cut has a finite side -/

section Ends
open CategoryTheory SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Every infinite component of `G - K` contains an end. -/
lemma exists_end_of_infinite [LocallyFinite G] [Fact G.Preconnected] (K : Finset V)
    (C : G.ComponentCompl K) (hC : C.supp.Infinite) :
    ∃ s ∈ G.end, s (Opposite.op K) = C := by
  have hV : Infinite V := Set.infinite_univ_iff.1 (hC.mono (Set.subset_univ _))
  let F := G.componentComplFunctor
  have hML : F.IsMittagLeffler := F.isMittagLeffler_of_exists_finite_range
    fun j => ⟨j, 𝟙 j, Set.toFinite _⟩
  have hne : ∀ j, Nonempty (F.toEventualRanges.obj j) := F.toEventualRanges_nonempty hML
  have hfin : ∀ j, Finite (F.toEventualRanges.obj j) := fun j =>
    inferInstanceAs (Finite (F.eventualRange j))
  obtain ⟨s, hs⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
    (F.surjective_toEventualRanges hML) (Opposite.op K)
    ⟨C, (G.infinite_iff_in_eventualRange (K := Opposite.op K) C).1 hC⟩
  refine ⟨_, (F.toEventualRangesSectionsEquiv s).2, ?_⟩
  exact congrArg Subtype.val hs

/-- If `K` covers the edges between `Y` and `Yᶜ` and `Y` is infinite, then some infinite component
of `G - K` lies inside `Y`. -/
lemma exists_component_subset [LocallyFinite G] [Fact G.Preconnected] (K : Finset V) (Y : Set V)
    (hY : Y.Infinite) (hK : ∀ u ∈ Y, ∀ v ∉ Y, G.Adj u v → u ∈ K ∨ v ∈ K) :
    ∃ C : G.ComponentCompl K, C.supp.Infinite ∧ C.supp ⊆ Y := by
  have hY' : Infinite ↥(Y \ (K : Set V)) := (hY.sdiff K.finite_toSet).to_subtype
  obtain ⟨C, hC⟩ := Finite.exists_infinite_fiber
    (fun y : ↥(Y \ (K : Set V)) => G.componentComplMk (K := (K : Set V)) y.2.2)
  have hC' := Set.infinite_coe_iff.1 hC
  refine ⟨C, ?_, ?_⟩
  · refine (hC'.image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2.2, hy⟩
  · obtain ⟨y, hy⟩ := hC'.nonempty
    let p : G.ComponentCompl (K : Set V) → Prop :=
      ComponentCompl.lift (fun v _ => v ∈ Y) (by
        intro v w hv hw hvw
        by_contra hne
        by_cases h1 : v ∈ Y <;> by_cases h2 : w ∈ Y
        · exact hne (by simp [h1, h2])
        · exact (hK v h1 w h2 hvw).elim hv hw
        · exact (hK w h2 v h1 hvw.symm).elim hw hv
        · exact hne (by simp [h1, h2]))
    have hpC : p C := by rw [← hy]; exact y.2.1
    rintro v ⟨hv, rfl⟩
    exact hpC

/-- In a connected locally finite graph that is finite or one-ended, if a finite set `K` covers
the edges between `X` and `Xᶜ`, then `X` or `Xᶜ` is finite. -/
theorem finite_side [LocallyFinite G] (hG : G.Connected) (hend : FiniteOrOneEnded G)
    (K : Finset V) (X : Set V) (hK : ∀ u ∈ X, ∀ v ∉ X, G.Adj u v → u ∈ K ∨ v ∈ K) :
    X.Finite ∨ Xᶜ.Finite := by
  rcases hend with hfin | hend
  · exact Or.inl (Set.toFinite _)
  by_contra! hcon
  have : Fact G.Preconnected := ⟨hG.preconnected⟩
  obtain ⟨C, hC, hCX⟩ := exists_component_subset K X hcon.1 hK
  obtain ⟨D, hD, hDX⟩ := exists_component_subset K Xᶜ hcon.2
    (fun u hu v hv h => (hK v (not_not.1 hv) u hu h.symm).symm)
  obtain ⟨s, hs, hsC⟩ := exists_end_of_infinite K C hC
  obtain ⟨s', hs', hsD⟩ := exists_end_of_infinite K D hD
  obtain ⟨ω, hω⟩ := Set.encard_eq_one.1 hend
  rw [hω, Set.mem_singleton_iff] at hs hs'
  have hCD : C = D := by rw [← hsC, ← hsD, hs, hs']
  obtain ⟨v, hv⟩ := hC.nonempty
  exact hDX (hCD ▸ hv) (hCX hv)

end Ends

/-! ### Regular bipartite digraphs -/

section Main

variable {V E : Type} {tail head : E → V} {A : Set V} {d : ℕ}

lemma underlying_adj {u v : V} : (underlying tail head).Adj u v ↔
    u ≠ v ∧ ((∃ e, tail e = u ∧ head e = v) ∨ ∃ e, tail e = v ∧ head e = u) := by
  simp [underlying, SimpleGraph.fromRel_adj]

lemma IsRegular.finite_star (hreg : IsRegular tail head d) (v : V) :
    (star tail head v).Finite := Set.finite_of_encard_eq_coe (hreg v)

lemma IsRegular.finite_neighborSet (hreg : IsRegular tail head d) (v : V) :
    ((underlying tail head).neighborSet v).Finite := by
  refine (((hreg.finite_star v).image head).union ((hreg.finite_star v).image tail)).subset ?_
  intro w hw
  rw [SimpleGraph.mem_neighborSet, underlying_adj] at hw
  obtain ⟨_, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩ := hw
  · exact Or.inl ⟨e, Or.inl h1, h2⟩
  · exact Or.inr ⟨e, Or.inr h2, h1⟩

/-- Every finite cut, directed or not, has a finite side. -/
theorem finite_cut_side (hconn : (underlying tail head).Connected)
    (hreg : IsRegular tail head d) (hend : FiniteOrOneEnded (underlying tail head)) (X : Set V)
    (hX : {e | ¬ (tail e ∈ X ↔ head e ∈ X)}.Finite) : X.Finite ∨ Xᶜ.Finite := by
  classical
  let _ : (underlying tail head).LocallyFinite := fun v => (hreg.finite_neighborSet v).fintype
  refine finite_side hconn hend (hX.toFinset.image tail) X ?_
  intro u hu v hv huv
  rw [underlying_adj] at huv
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := huv
  · exact Or.inl ⟨e, by tauto, rfl⟩
  · exact Or.inr ⟨e, by tauto, rfl⟩

lemma star_of_mem (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) {a : V} (ha : a ∈ A) :
    star tail head a = tail ⁻¹' {a} := by
  ext e
  simp only [star, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro rfl; exact absurd ha (hbip e).2

lemma star_of_notMem (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) {b : V} (hb : b ∉ A) :
    star tail head b = head ⁻¹' {b} := by
  ext e
  simp only [star, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, or_iff_right_iff_imp]
  rintro rfl; exact absurd (hbip e).1 hb

lemma isPerfectMatching_iff {P : Set E} :
    IsPerfectMatching tail head P ↔ ∀ v, (P ∩ star tail head v).encard = ((1 : ℕ) : ℕ∞) := by
  refine forall_congr' fun v => ?_
  rw [Nat.cast_one, Set.encard_eq_one]
  simp only [ExistsUnique, Set.eq_singleton_iff_unique_mem, Set.mem_inter_iff]

/-- Counting in a dicut `B` with a finite side, for a set `S` with `k` edges at each vertex:
`|S ∩ B| + k * p = k * q`, where `p` and `q` depend only on the side. -/
lemma exists_count (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) {X : Set V}
    (hdi : ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X)) (hfin : X.Finite ∨ Xᶜ.Finite) :
    ∃ p q : ℕ, ∀ (S : Set E) (k : ℕ), (∀ v, (S ∩ star tail head v).encard = k) →
      (S ∩ {e | tail e ∈ X ∧ head e ∉ X}).encard + ((k * p : ℕ) : ℕ∞) = ((k * q : ℕ) : ℕ∞) := by
  classical
  rcases hfin with hX | hX
  · let a := hX.toFinset.filter (· ∈ A)
    let b := hX.toFinset.filter (· ∉ A)
    refine ⟨b.card, a.card, fun S k hS => ?_⟩
    rw [← encard_preimage S tail k a fun v hv => by
        rw [← star_of_mem hbip (by simp [a] at hv; exact hv.2)]; exact hS v,
      ← encard_preimage S head k b fun v hv => by
        rw [← star_of_notMem hbip (by simp [b] at hv; exact hv.2)]; exact hS v,
      ← Set.encard_union_eq]
    · congr 1; ext e
      have := hbip e; have := hdi e
      simp [a, b]; tauto
    · rw [Set.disjoint_left]; rintro e ⟨_, _, h⟩ ⟨_, h'⟩
      simp [b] at h'; exact h h'.1
  · let a := hX.toFinset.filter (· ∈ A)
    let b := hX.toFinset.filter (· ∉ A)
    refine ⟨a.card, b.card, fun S k hS => ?_⟩
    rw [← encard_preimage S tail k a fun v hv => by
        rw [← star_of_mem hbip (by simp [a] at hv; exact hv.2)]; exact hS v,
      ← encard_preimage S head k b fun v hv => by
        rw [← star_of_notMem hbip (by simp [b] at hv; exact hv.2)]; exact hS v,
      ← Set.encard_union_eq]
    · congr 1; ext e
      have := hbip e; have := hdi e
      simp [a, b]; tauto
    · rw [Set.disjoint_left]; rintro e ⟨_, h, _⟩ ⟨_, h'⟩
      simp [a] at h'; exact h'.1 h

/-- For a perfect matching `P`, every finite dicut `B` satisfies `|B| = d * |P ∩ B|`. -/
theorem encard_dicut (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A)
    (hconn : (underlying tail head).Connected) (hreg : IsRegular tail head d)
    (hend : FiniteOrOneEnded (underlying tail head)) {P : Set E}
    (hP : IsPerfectMatching tail head P) {B : Set E} (hB : IsDicut tail head B) (hBf : B.Finite) :
    B.encard = d * (P ∩ B).encard := by
  obtain ⟨X, rfl, hdi⟩ := hB
  have hside := finite_cut_side hconn hreg hend X (hBf.subset fun e he => by
    have := hdi e
    simp only [Set.mem_ofPred_eq] at he ⊢; tauto)
  obtain ⟨p, q, hpq⟩ := exists_count hbip hdi hside
  have h1 := hpq P 1 (isPerfectMatching_iff.1 hP)
  have h2 := hpq Set.univ d fun v => by rw [Set.univ_inter]; exact hreg v
  rw [Set.univ_inter] at h2
  have hPf := hBf.subset (Set.inter_subset_right (s := P))
  rw [← hBf.cast_ncard_eq] at h2 ⊢
  rw [← hPf.cast_ncard_eq] at h1 ⊢
  norm_cast at h1 h2 ⊢
  simp only [one_mul] at h1
  rw [← h1, mul_add] at h2
  exact Nat.add_right_cancel h2

theorem IsPerfectMatching.isFinitaryDijoin (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A)
    (hconn : (underlying tail head).Connected) (hreg : IsRegular tail head d)
    (hend : FiniteOrOneEnded (underlying tail head)) {P : Set E}
    (hP : IsPerfectMatching tail head P) : IsFinitaryDijoin tail head P := by
  intro B hB hBf hBn
  by_contra h
  have := encard_dicut hbip hconn hreg hend hP hB hBf
  rw [Set.not_nonempty_iff_eq_empty.1 h, Set.encard_empty, mul_zero, Set.encard_eq_zero] at this
  exact hBn.ne_empty this

/-- Let `G` be a connected `d`-regular bipartite multigraph, with `1 ≤ d`, that is finite or
one-ended, with all edges directed from `A` to `Aᶜ`. Then every perfect matching forms an optimal
pair with the stars of the vertices of `A`, and the edges can be partitioned into `d` perfect
matchings, each of which is a finitary dijoin. -/
theorem regular_bipartite_optimal (V E : Type) (tail head : E → V) (A : Set V) (d : ℕ) (_hd : 1 ≤ d)
    (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) (hconn : (underlying tail head).Connected)
    (hreg : IsRegular tail head d) (hend : FiniteOrOneEnded (underlying tail head)) :
    (∀ P, IsPerfectMatching tail head P → IsOptimalPair tail head P (star tail head '' A)) ∧
    ∃ M : Fin d → Set E,
      (∀ i, IsPerfectMatching tail head (M i) ∧ IsFinitaryDijoin tail head (M i)) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧ ⋃ i, M i = Set.univ := by
  constructor
  · intro P hP
    refine ⟨?_, ?_, hP.isFinitaryDijoin hbip hconn hreg hend, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨⟨{a}, ?_, ?_⟩, hreg.finite_star a⟩
      · rw [star_of_mem hbip ha]; ext e
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, iff_self_and]
        rintro - rfl; exact (hbip e).2 ha
      · rintro e ⟨-, he⟩
        rw [Set.mem_singleton_iff] at he
        exact (hbip e).2 (he ▸ ha)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [Function.onFun, id, id, Set.disjoint_left]
      intro e h1 h2
      rw [star_of_mem hbip ha] at h1
      rw [star_of_mem hbip hb] at h2
      exact hab (by rw [show a = b from h1.symm.trans h2])
    · intro e _
      exact ⟨_, ⟨tail e, (hbip e).1, rfl⟩, Or.inl rfl⟩
    · rintro _ ⟨a, -, rfl⟩
      rw [Set.ncard_eq_one, ← Set.encard_eq_one]
      exact isPerfectMatching_iff.1 hP a
  · let t : E → A := fun e => ⟨tail e, (hbip e).1⟩
    let h : E → ↥Aᶜ := fun e => ⟨head e, (hbip e).2⟩
    have ht : ∀ a : A, t ⁻¹' {a} = star tail head a := fun a => by
      rw [star_of_mem hbip a.2]; ext e; simp [t, Subtype.ext_iff]
    have hh : ∀ b : ↥Aᶜ, h ⁻¹' {b} = star tail head b := fun b => by
      rw [star_of_notMem hbip b.2]; ext e; simp [h, Subtype.ext_iff]
    obtain ⟨M, hM, hdis, hU⟩ := Reg.decompose (t := t) (h := h) d (S := Set.univ)
      ⟨fun a => by rw [ht, Set.univ_inter]; exact hreg a,
        fun b => by rw [hh, Set.univ_inter]; exact hreg b⟩
    refine ⟨M, fun i => ?_, hdis, hU⟩
    have hPM : IsPerfectMatching tail head (M i) := isPerfectMatching_iff.2 fun v => by
      by_cases hv : v ∈ A
      · have := (hM i).1 ⟨v, hv⟩; rwa [ht] at this
      · have := (hM i).2 ⟨v, hv⟩; rwa [hh] at this
    exact ⟨hPM, hPM.isFinitaryDijoin hbip hconn hreg hend⟩

/-- In particular, there is an optimal pair. -/
theorem regular_bipartite_exists (V E : Type) (tail head : E → V) (A : Set V) (d : ℕ) (hd : 1 ≤ d)
    (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) (hconn : (underlying tail head).Connected)
    (hreg : IsRegular tail head d) (hend : FiniteOrOneEnded (underlying tail head)) :
    ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑 := by
  obtain ⟨h, M, hM, -⟩ := regular_bipartite_optimal V E tail head A d hd hbip hconn hreg hend
  exact ⟨M ⟨0, hd⟩, _, h _ (hM _).1⟩

/-- The stars of the vertices of `A` are pairwise nested: their shores are disjoint. -/
theorem stars_nested (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) :
    (star tail head '' A).Pairwise (IsNested tail head) := by
  have key : ∀ a ∈ A, star tail head a = {e | tail e ∈ ({a} : Set V) ∧ head e ∉ ({a} : Set V)} ∧
      ∀ e, ¬ (tail e ∉ ({a} : Set V) ∧ head e ∈ ({a} : Set V)) := by
    intro a ha
    have hne : ∀ e, head e ≠ a := fun e h => (hbip e).2 (h ▸ ha)
    refine ⟨?_, fun e he => hne e he.2⟩
    rw [star_of_mem hbip ha]
    ext e
    simp [hne e]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  refine ⟨{a}, {b}, key a ha, key b hb, Or.inr (Or.inr (Or.inl ?_))⟩
  rintro x rfl hx
  exact hab (by rw [Set.mem_singleton_iff.mp hx])

end Main

end InfiniteLucchesiYounger
