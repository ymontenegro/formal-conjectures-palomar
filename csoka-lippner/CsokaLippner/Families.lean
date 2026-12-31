/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.AlternatingPaths

@[expose] public section

/-!
# The process with forbidden edges, tough vertices and families

Definitions 4.2, 4.6, 4.9 and 4.10 of the article, and Claims 4.11, 4.12 and 4.14 with Corollary
4.15. The age of a vertex is measured by the length of the shortest path to it.
-/

namespace CsokaLippner
variable {V : Type*}

/-- One step of Definition 4.2. `E` is the set of forbidden edges, oriented outwards. -/
def grow (G M : SimpleGraph V) (S X : Set V) (k : ℕ) (E : Set (V × V)) : Set V :=
  X ∪ {v | v ∉ X ∧ ∃ w, w ∉ X ∧ M.Adj v w ∧ ∃ m ≤ k, ∃ p, IsAltPath G M 0 p (2*m+2) ∧ p 0 ∈ S ∧
    (∀ i ≤ 2*m, p i ∈ X) ∧ (p (2*m), p (2*m+1)) ∉ E ∧
    ((p (2*m+1) = v ∧ p (2*m+2) = w) ∨ (p (2*m+1) = w ∧ p (2*m+2) = v))}

/-- **Definition 4.2**: the sets `X n` with forbidden edges `E n`, starting from free vertices. -/
structure Process (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (E : ℕ → Set (V × V)) :
    Prop where
  matching : IsMatching G M
  free : ∀ s ∈ S, ∀ v, ¬ M.Adj s v
  zero : X 0 = S
  succ : ∀ k, X (k+1) = grow G M S (X k) k (E k)

section defs
variable (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V)

/-- `v` is a head: it is the end of an odd alternating path of length at most `2n` in `X n`. -/
def IsHead (n : ℕ) (v : V) : Prop := ∃ l ≤ 2*n, l % 2 = 1 ∧ ∃ s ∈ S, AltReach G M 0 (X n) s v l
/-- `v` is a tail: it is the end of a nonempty even alternating path of length at most `2n` in
`X n`. -/
def IsTail (n : ℕ) (v : V) : Prop := ∃ l ≤ 2*n, 2 ≤ l ∧ l % 2 = 0 ∧ ∃ s ∈ S,
    AltReach G M 0 (X n) s v l
/-- `B_n`: the vertices that are both heads and tails. -/
def BothSet (n : ℕ) : Set V := {v | IsHead G M S X n v ∧ IsTail G M S X n v}
/-- `H_n`: the vertices that are heads and not tails. -/
def HeadSet (n : ℕ) : Set V := {v | IsHead G M S X n v ∧ ¬ IsTail G M S X n v}
/-- `T_n ∪ S`: the starting vertices, and the vertices that are tails and not heads. -/
def TailSet (n : ℕ) : Set V := {v | v ∈ S ∨ (IsTail G M S X n v ∧ ¬ IsHead G M S X n v)}
/-- **Definition 4.6**: a vertex of `T_n ∪ S` is tough if it has a neighbour in `B_n` and is not a
head at time `n + 1`. -/
def IsTough (n : ℕ) (x : V) : Prop :=
  x ∈ TailSet G M S X n ∧ (∃ b ∈ BothSet G M S X n, G.Adj x b) ∧ ¬ IsHead G M S X (n+1) x
/-- The least length of an even alternating path from `S` to `x` in `X n`. -/
noncomputable def ell (n : ℕ) (x : V) : ℕ :=
  sInf {l | l % 2 = 0 ∧ ∃ s ∈ S, AltReach G M 0 (X n) s x l}
/-- The descendent property of **Definition 4.9**, with the age of `x` measured by path length:
`2 a(x) = 2 n - ell n x`. -/
def IsDescendent (n : ℕ) (x : V) (D : Set V) : Prop :=
  D ⊆ X n ∧ ∀ y ∈ D, ∃ o e, o % 2 = 1 ∧ e % 2 = 0 ∧ AltReach G M 0 (D ∪ {x}) x y o ∧
    AltReach G M 0 (D ∪ {x}) x y e ∧ o + e + ell G M S X n x ≤ 2*n + 1
/-- **Definition 4.10**: the family of `x`. -/
def family (n : ℕ) (x : V) : Set V := {y | ∃ D, IsDescendent G M S X n x D ∧ y ∈ D}
end defs

variable {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V} {E : ℕ → Set (V × V)}
  {n k l c : ℕ} {x y z w s : V} {A : Set V}

/-- The partner of the end of an even path is the vertex before it. -/
lemma AltReach.pred_partner (hM : IsMatching G M) (h : AltReach G M 0 A x y l) (hl : l % 2 = 0)
    (h0 : 0 < l)
    (hy : M.Adj y w) : AltReach G M 0 A x w (l-1) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  have := h1.matched (i := l-1) (by omega) (by omega)
  rw [show l-1+1 = l by omega, h3] at this
  rw [hM.2 _ _ _ hy this.symm, ← h2]
  exact (h1.seg (i := 0) (j := l-1) (by omega) (by omega) (fun t _ ht => h4 t (by omega)))

/-- An odd path that ends at `z` extends to the partner of `z`. -/
lemma AltReach.ext_partner (hM : IsMatching G M) (h : AltReach G M 0 A x z l) (hl : l % 2 = 1)
    (hz : M.Adj z w) (hx : ¬ M.Adj x z) : AltReach G M 0 (A ∪ {w}) x w (l+1) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  have hn : ∀ i ≤ l, p i ≠ w := by
    intro i hi e
    rcases Nat.eq_zero_or_pos i with h5 | h5
    · subst h5; rw [h2] at e; exact hx (e ▸ hz.symm)
    · rcases Nat.mod_two_eq_zero_or_one i with h6 | h6
      · have := h1.matched (i := i-1) (by omega) (by omega)
        rw [show i-1+1 = i by omega, e] at this
        have := h1.1 _ (by omega) _ le_rfl ((hM.2 _ _ _ this.symm hz.symm).trans h3.symm)
        omega
      · rcases Nat.lt_or_ge i l with h7 | h7
        · have := h1.matched (i := i) (by omega) (by omega)
          rw [e] at this
          have := h1.1 _ (by omega) _ le_rfl ((hM.2 _ _ _ this hz.symm).trans h3.symm)
          omega
        · rw [show i = l by omega, h3] at e
          exact hz.ne e
  have h5 : AltReach G M 0 (A ∩ {v | v ≠ w}) x z l :=
      ⟨p, h1, h2, h3, fun i hi => ⟨h4 i hi, hn i hi⟩⟩
  refine (h5.glue (B := {z, w}) (AltReach.edge (hM.1 hz) (by simp [hz]; omega) (by simp) (by simp))
      ?_).mono ?_
  · rintro v ⟨-, hv⟩ (rfl | rfl)
    · rfl
    · exact absurd rfl hv
  · rintro v (hv | rfl | rfl)
    · exact Or.inl hv.1
    · exact Or.inl h5.right_mem.1
    · exact Or.inr rfl

namespace Process
variable (H : Process G M S X E)
include H

lemma mono_succ (n : ℕ) : X n ⊆ X (n+1) := by
  rw [H.succ]; exact Set.subset_union_left

lemma mono (h : n ≤ k) : X n ⊆ X k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (H.mono_succ _)

lemma S_sub (n : ℕ) : S ⊆ X n := by
  have := H.mono (Nat.zero_le n); rwa [H.zero] at this

lemma partner : ∀ {n v w}, v ∈ X n → M.Adj v w → w ∈ X n := by
  intro n
  induction n with
  | zero => intro v w hv hw; rw [H.zero] at hv; exact absurd hw (H.free v hv w)
  | succ n ih =>
    intro v w hv hw
    rw [H.succ] at hv ⊢
    rcases hv with hv | ⟨hv, w', hw', hvw, m, hm, p, h1, h2, h3, h4, h5⟩
    · exact Or.inl (ih hv hw)
    · obtain rfl := H.matching.2 _ _ _ hw hvw
      exact Or.inr ⟨hw', v, hv, hvw.symm, m, hm, p, h1, h2, h3, h4, h5.symm.imp id id⟩

/-- Remark 4.3. -/
lemma reach : ∀ {n v}, v ∈ X n → v ∈ S ∨ ∃ w, M.Adj v w ∧
    (IsTail G M S X n v ∨ IsTail G M S X n w) := by
  intro n
  induction n with
  | zero => intro v hv; rw [H.zero] at hv; exact Or.inl hv
  | succ n ih =>
    intro v hv
    have up : ∀ u, IsTail G M S X n u → IsTail G M S X (n+1) u := by
      rintro u ⟨l, h1, h2, h3, s, h4, h5⟩
      exact ⟨l, by omega, h2, h3, s, h4, h5.mono (H.mono_succ n)⟩
    have hv' := hv
    rw [H.succ] at hv
    rcases hv with hv | ⟨hv, w', hw', hvw, m, hm, p, h1, h2, h3, h4, h5⟩
    · rcases ih hv with h | ⟨w, h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h, h'.imp (up _) (up _)⟩
    · refine Or.inr ⟨w', hvw, ?_⟩
      have hw := H.partner hv' hvw
      have hP : AltReach G M 0 (X (n+1)) (p 0) (p (2*m+2)) (2*m+2) := by
        refine ⟨p, h1, rfl, rfl, fun i hi => ?_⟩
        rcases Nat.lt_or_ge (2*m) i with h6 | h6
        · rcases (show i = 2*m+1 ∨ i = 2*m+2 by omega) with rfl | rfl <;>
            rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2] <;> assumption
        · exact H.mono_succ n (h3 i h6)
      rcases h5 with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr ⟨_, by omega, by omega, by omega, _, h2, e ▸ hP⟩
      · exact Or.inl ⟨_, by omega, by omega, by omega, _, h2, e ▸ hP⟩

lemma isHead_mono (h : n ≤ k) (hx : IsHead G M S X n x) : IsHead G M S X k x := by
  obtain ⟨l, h1, h2, s, h3, h4⟩ := hx
  exact ⟨l, by omega, h2, s, h3, h4.mono (H.mono h)⟩

lemma isTail_mono (h : n ≤ k) (hx : IsTail G M S X n x) : IsTail G M S X k x := by
  obtain ⟨l, h1, h2, h2', s, h3, h4⟩ := hx
  exact ⟨l, by omega, h2, h2', s, h3, h4.mono (H.mono h)⟩

lemma bothSet_mono (h : n ≤ k) : BothSet G M S X n ⊆ BothSet G M S X k :=
  fun _ hx => ⟨H.isHead_mono h hx.1, H.isTail_mono h hx.2⟩

omit H in
lemma bothSet_sub : BothSet G M S X n ⊆ X n := fun _ hx => by
  obtain ⟨_, _, _, _, _, h⟩ := hx.1; exact h.right_mem

lemma tailSet_sub : TailSet G M S X n ⊆ X n := by
  rintro x (hx | ⟨⟨_, _, _, _, _, _, h⟩, _⟩)
  · exact H.S_sub n hx
  · exact h.right_mem

omit H in
lemma isTail_matched (h : IsTail G M S X n x) : ∃ w, M.Adj x w := by
  obtain ⟨l, _, h1, h2, s, _, p, h3, _, h4, _⟩ := h
  have := h3.matched (i := l-1) (by omega) (by omega)
  rw [show l-1+1 = l by omega, h4] at this
  exact ⟨_, this.symm⟩

lemma isTail_not_S (h : IsTail G M S X n x) : x ∉ S := fun hx => by
  obtain ⟨w, hw⟩ := isTail_matched h; exact H.free x hx w hw

/-- Outside `S`, the matching exchanges heads and tails. -/
lemma isTail_partner (h : IsTail G M S X n x) (hw : M.Adj x w) : IsHead G M S X n w := by
  obtain ⟨l, h1, h2, h3, s, h4, h5⟩ := h
  exact ⟨l-1, by omega, by omega, s, h4, h5.pred_partner H.matching h3 (by omega) hw⟩

lemma isHead_partner (h : IsHead G M S X n x) (hw : M.Adj x w) : IsTail G M S X n w := by
  obtain ⟨l, h1, h2, s, h4, h5⟩ := h
  refine ⟨l+1, by omega, by omega, by omega, s, h4,
    (h5.ext_partner H.matching h2 hw (H.free s h4 x)).mono ?_⟩
  exact Set.union_subset subset_rfl (by simpa using H.partner h5.right_mem hw)

lemma bothSet_partner (h : x ∈ BothSet G M S X n) (hw : M.Adj x w) : w ∈ BothSet G M S X n :=
  ⟨H.isTail_partner h.2 hw, H.isHead_partner h.1 hw⟩

lemma ell_spec (h : x ∈ TailSet G M S X n) : ell G M S X n x % 2 = 0 ∧ ell G M S X n x ≤ 2*n ∧
    ∃ s ∈ S, AltReach G M 0 (X n) s x (ell G M S X n x) := by
  have key : ∃ l ≤ 2*n, l ∈ {l | l % 2 = 0 ∧ ∃ s ∈ S, AltReach G M 0 (X n) s x l} := by
    rcases h with h | ⟨⟨l, h1, _, h2, h3⟩, _⟩
    · refine ⟨0, by omega, rfl, x, h, fun _ => x, ⟨?_, ?_⟩, rfl, rfl, fun _ _ => H.S_sub n h⟩
      · intros; omega
      · intros; omega
    · exact ⟨l, h1, h2, h3⟩
  obtain ⟨l, hl, hl'⟩ := key
  have := Nat.sInf_mem ⟨l, hl'⟩
  exact ⟨this.1, (Nat.sInf_le hl').trans hl, this.2⟩

omit H in
lemma ell_le (hl : l % 2 = 0) (hs : s ∈ S) (h : AltReach G M 0 (X n) s x l) : ell G M S X n x ≤ l :=
  Nat.sInf_le ⟨hl, s, hs, h⟩

lemma IsTough.tailSet_mono (hx : x ∈ TailSet G M S X n) (h : n ≤ k) (hk : ¬ IsHead G M S X k x) :
    x ∈ TailSet G M S X k :=
  hx.imp id fun h' => ⟨H.isTail_mono h h'.1, hk⟩

lemma ell_mono (hx : x ∈ TailSet G M S X n) (h : n ≤ k) : ell G M S X k x ≤ ell G M S X n x := by
  obtain ⟨h1, _, s, hs, h2⟩ := H.ell_spec hx
  exact ell_le h1 hs (h2.mono (H.mono h))

omit H in
lemma IsDescendent.not_mem {D : Set V} (h : IsDescendent G M S X n x D) : x ∉ D := fun hx => by
  obtain ⟨o, _, h1, _, h2, _⟩ := h.2 x hx
  exact h2.ne (by omega) rfl

omit H in
lemma IsDescendent.sub_family (n : ℕ) (x : V) : IsDescendent G M S X n x (family G M S X n x) := by
  refine ⟨fun y ⟨D, h, hy⟩ => h.1 hy, fun y ⟨D, h, hy⟩ => ?_⟩
  obtain ⟨o, e, h1, h2, h3, h4, h5⟩ := h.2 y hy
  have : D ∪ {x} ⊆ family G M S X n x ∪ {x} :=
    Set.union_subset_union_left _ fun z hz => ⟨D, h, hz⟩
  exact ⟨o, e, h1, h2, h3.mono this, h4.mono this, h5⟩

lemma family_partner (hy : y ∈ family G M S X n x) (hw : M.Adj y w) : w ∈ family G M S X n x := by
  obtain ⟨o, e, h1, h2, h3, h4, h5⟩ := (IsDescendent.sub_family n x).2 y hy
  have hxy : x ≠ y := by rintro rfl; exact IsDescendent.not_mem (IsDescendent.sub_family n _) hy
  have he : e ≠ 0 := by
    rintro rfl
    obtain ⟨p, _, e1, e2, _⟩ := h4
    exact hxy (e1.symm.trans e2)
  have h6 := h4.pred_partner H.matching h2 (by omega) hw
  rcases h6.right_mem with h7 | h7
  · exact h7
  · exact absurd h7.symm (h6.ne (by omega))

lemma family_not_S (hy : y ∈ family G M S X n x) : y ∉ S := fun hs => by
  obtain ⟨o, e, h1, h2, h3, h4, h5⟩ := (IsDescendent.sub_family n x).2 y hy
  have hxy : x ≠ y := by rintro rfl; exact IsDescendent.not_mem (IsDescendent.sub_family n _) hy
  obtain ⟨p, e0, e1, e2, _⟩ := h4
  have he : e ≠ 0 := by
    rintro rfl
    exact hxy (e1.symm.trans e2)
  have := e0.matched (i := e-1) (by omega) (by omega)
  rw [show e-1+1 = e by omega, e2] at this
  exact H.free y hs _ this.symm

lemma IsDescendent.up {D : Set V} (h : IsDescendent G M S X n x D) (hx : x ∈ TailSet G M S X n)
    (hk : n ≤ k) :
    IsDescendent G M S X k x D := by
  refine ⟨h.1.trans (H.mono hk), fun y hy => ?_⟩
  obtain ⟨o, e, h1, h2, h3, h4, h5⟩ := h.2 y hy
  have := H.ell_mono hx hk
  exact ⟨o, e, h1, h2, h3, h4, by omega⟩

lemma family_mono (hx : x ∈ TailSet G M S X n) (hk : n ≤ k) :
    family G M S X n x ⊆ family G M S X k x :=
  fun _ ⟨D, h, hy⟩ => ⟨D, IsDescendent.up H h hx hk, hy⟩

/-- A path from `S` that enters the family of `x` without passing through `x` gives an odd path
to `x`. -/
lemma entry_path (hx : x ∈ TailSet G M S X n) {q : ℕ → V} {L j : ℕ} (hq : IsAltPath G M 0 q L)
    (h0 : q 0 ∈ S)
    (hX : ∀ t ≤ L, q t ∈ X n) (hj : j ≤ L) (hF : q j ∈ family G M S X n x)
    (hqx : ∀ t ≤ j, q t ≠ x) : ∃ i e z, i ≤ j ∧ i % 2 = 1 ∧ e % 2 = 0 ∧
      e + ell G M S X n x ≤ 2*n ∧ AltReach G M 0 (family G M S X n x ∪ {x}) x z e ∧
      AltReach G M 0 (X n) (q 0) x (i+e) := by
  classical
  have hex : ∃ i, i ≤ j ∧ q i ∈ family G M S X n x := ⟨j, le_rfl, hF⟩
  obtain ⟨hi, hiF⟩ := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, q i ∉ family G M S X n x := fun i h1 h2 =>
    Nat.find_min hex h1 ⟨by omega, h2⟩
  generalize Nat.find hex = i at *
  have hi0 : i ≠ 0 := by rintro rfl; exact H.family_not_S hiF h0
  have hodd : i % 2 = 1 := by
    by_contra h
    have := hq.matched (i := i-1) (by omega) (by omega)
    rw [show i-1+1 = i by omega] at this
    exact hmin (i-1) (by omega) (H.family_partner hiF this.symm)
  obtain ⟨o, e, h1, h2, h3, h4, h5⟩ := (IsDescendent.sub_family n x).2 _ hiF
  have hFX := (IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n x).1
  have hP : AltReach G M 0 ({v | ∃ t ≤ i, v = q t} ∪ (family G M S X n x ∪ {x})) (q 0) x
      ((i-0)+e) := by
    refine (hq.seg (A := {v | ∃ t ≤ i, v = q t}) (i := 0) (j := i) (by omega) (by omega)
      (fun t _ h => ⟨t, h, rfl⟩)).glue (h4.rev.congr (by omega)) ?_
    rintro v ⟨t, ht, rfl⟩ (h6 | h6)
    · rcases Nat.lt_or_ge t i with h7 | h7
      · exact absurd h6 (hmin t h7)
      · rw [show t = i by omega]
    · exact absurd h6 (hqx t (by omega))
  refine ⟨i, e, q i, hi, hodd, h2, by omega, h4, hP.mono ?_⟩
  rintro v (⟨t, ht, rfl⟩ | h6 | rfl)
  · exact hX t (by omega)
  · exact hFX h6
  · exact H.tailSet_sub hx

/-- A path from `S` that enters the family of `x` without passing through `x` enters it late. -/
lemma entry (hx : IsTough G M S X n x) {q : ℕ → V} {L j : ℕ} (hq : IsAltPath G M 0 q L)
    (h0 : q 0 ∈ S)
    (hX : ∀ t ≤ L, q t ∈ X n) (hj : j ≤ L) (hF : q j ∈ family G M S X n x)
    (hqx : ∀ t ≤ j, q t ≠ x) : ell G M S X n x + 2 ≤ j := by
  obtain ⟨i, e, z, h1, h2, h3, h4, -, h5⟩ := H.entry_path hx.1 hq h0 hX hj hF hqx
  by_contra hlt
  exact hx.2.2 ⟨_, by omega, by omega, q 0, h0, h5.mono (H.mono_succ n)⟩

omit H in
lemma tough_not_isHead (H : Process G M S X E) (hx : IsTough G M S X n x) : ¬ IsHead G M S X n x :=
  fun h => hx.2.2 (H.isHead_mono (Nat.le_succ n) h)

/-- **Claim 4.12**: the family of a tough vertex is contained in `B_n`. -/
theorem claim_4_12 (hx : IsTough G M S X n x) : family G M S X n x ⊆ BothSet G M S X n := by
  intro y hy
  obtain ⟨h1, h2, s, hs, p, hp, e0, e1, hpX⟩ := H.ell_spec hx.1
  subst e0
  have hD := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n x
  have hdis : ∀ v, v ∈ {v | ∃ t ≤ ell G M S X n x, v = p t} → v ∈ family G M S X n x ∪ {x} →
      v = x := by
    rintro v ⟨t, ht, rfl⟩ (h | h)
    · exfalso
      have htn : t ≠ ell G M S X n x := by
        intro h'; rw [h', e1] at h; exact IsDescendent.not_mem hD h
      have := H.entry hx hp hs hpX ht h (fun r hr h' => by
        have := hp.1 r (by omega) _ le_rfl (h'.trans e1.symm); omega)
      omega
    · exact h
  have hP : AltReach G M 0 {v | ∃ t ≤ ell G M S X n x, v = p t} (p 0) x (ell G M S X n x) :=
    ⟨p, hp, rfl, e1, fun i hi => ⟨i, hi, rfl⟩⟩
  have hsub : {v | ∃ t ≤ ell G M S X n x, v = p t} ∪ (family G M S X n x ∪ {x}) ⊆ X n := by
    rintro v (⟨t, ht, rfl⟩ | h | rfl)
    · exact hpX t ht
    · exact hD.1 h
    · exact H.tailSet_sub hx.1
  obtain ⟨o, e, k1, k2, k3, k4, k5⟩ := hD.2 y hy
  have hxy : x ≠ y := fun h => IsDescendent.not_mem hD (h ▸ hy)
  have he : e ≠ 0 := by
    rintro rfl
    obtain ⟨p, _, e1, e2, _⟩ := k4
    exact hxy (e1.symm.trans e2)
  exact ⟨⟨_, by omega, by omega, _, hs, (hP.glue (k3.congr (by omega)) hdis).mono hsub⟩,
    ⟨_, by omega, by omega, by omega, _, hs, (hP.glue (k4.congr (by omega)) hdis).mono hsub⟩⟩

/-- **Claim 4.11**: the neighbours of a tough vertex in `B_n` belong to its family. -/
theorem claim_4_11 (hx : IsTough G M S X n x) (hy : y ∈ BothSet G M S X n) (hxy : G.Adj x y) :
    y ∈ family G M S X n x := by
  have hnM : ¬ M.Adj x y := fun h => tough_not_isHead H hx (H.bothSet_partner hy h.symm).1
  obtain ⟨l, h1, h2, h3, s, hs, p, hp, rfl, e1, hpX⟩ := hy.2
  by_cases hxp : ∃ i ≤ l, p i = x
  · obtain ⟨r, hr, hrx⟩ := hxp
    have hP0 : AltReach G M 0 (X n) (p 0) x r := hrx ▸
      (hp.seg (i := 0) (j := r) (by omega) hr (fun t _ _ => hpX t (by omega)))
    have hr2 : r % 2 = 0 := by
      by_contra h
      exact tough_not_isHead H hx ⟨r, by omega, by omega, _, hs, hP0⟩
    have hell := ell_le hr2 hs hP0
    have hrl : r ≠ l := by rintro rfl; exact hxy.ne (hrx.symm.trans e1)
    refine ⟨{v | ∃ t, r < t ∧ t ≤ l ∧ v = p t}, ⟨?_, ?_⟩, l, by omega, le_rfl, e1.symm⟩
    · rintro v ⟨t, _, ht, rfl⟩; exact hpX t ht
    rintro z ⟨t, ht1, ht2, rfl⟩
    have F : AltReach G M 0 ({v | ∃ t, r < t ∧ t ≤ l ∧ v = p t} ∪ {x}) x (p t) (t - r) := by
      have := hp.seg (A := {v | ∃ t, r < t ∧ t ≤ l ∧ v = p t} ∪ {x}) (i := r) (j := t)
        (by omega) ht2 (fun u h h' => by
          rcases Nat.lt_or_ge r u with h6 | h6
          · exact Or.inl ⟨u, h6, by omega, rfl⟩
          · exact Or.inr (by rw [show u = r by omega]; exact hrx))
      rw [hrx] at this
      exact this.congr (by omega)
    have R : AltReach G M 0 ({v | ∃ t, r < t ∧ t ≤ l ∧ v = p t} ∪ {x}) x (p t) (1 + (l - t)) := by
      have e := AltReach.edge (M := M) (c := 0) (A := {x, y}) hxy (by simp [hnM]) (by simp)
          (by simp)
      have b := hp.segRev (A := {v | ∃ t, r < t ∧ t ≤ l ∧ v = p t}) (i := t) (j := l) ht2 le_rfl
        (fun u h h' => ⟨u, by omega, h', rfl⟩)
      rw [e1] at b
      refine (e.glue (b.congr (by omega)) ?_).mono ?_
      · rintro v (rfl | rfl) ⟨u, h6, h7, h8⟩
        · have := hp.1 r hr u h7 (hrx.trans h8); omega
        · rfl
      · rintro v ((rfl | rfl) | h)
        · exact Or.inr rfl
        · exact Or.inl ⟨l, by omega, le_rfl, e1.symm⟩
        · exact Or.inl h
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exact ⟨_, _, by omega, by omega, R, F, by omega⟩
    · exact ⟨_, _, by omega, by omega, F, R, by omega⟩
  · push Not at hxp
    exfalso
    have hP : AltReach G M 0 (X n ∩ {v | v ≠ x}) (p 0) y l :=
      ⟨p, hp, rfl, e1, fun i hi => ⟨hpX i hi, hxp i hi⟩⟩
    have e := AltReach.edge (M := M) (c := 0 + l) (A := {y, x}) hxy.symm
      (by simp only [M.adj_comm y x, hnM, false_iff]; omega) (by simp) (by simp)
    refine hx.2.2 ⟨l+1, by omega, by omega, _, hs, (hP.glue e ?_).mono ?_⟩
    · rintro v ⟨_, hv⟩ (rfl | rfl)
      · rfl
      · exact absurd rfl hv
    · refine Set.Subset.trans ?_ (H.mono_succ n)
      rintro v (h | rfl | rfl)
      · exact h.1
      · exact bothSet_sub hy
      · exact H.tailSet_sub hx.1

lemma tough_not_bothSet (hx : IsTough G M S X n x) : x ∉ BothSet G M S X n :=
  fun h => tough_not_isHead H hx h.1

private lemma claim_4_14_aux (hx : IsTough G M S X n x) (hy : IsTough G M S X n y) (hxy : x ≠ y)
    {lx ly : ℕ}
    (h1 : ∃ z ∈ family G M S X n x ∩ family G M S X n y,
        AltReach G M 0 (family G M S X n x ∪ {x}) x z lx)
    (h2 : ∀ l < lx, ¬ ∃ z ∈ family G M S X n x ∩ family G M S X n y,
      AltReach G M 0 (family G M S X n x ∪ {x}) x z l)
    (h3 : ∀ l, (∃ z ∈ family G M S X n x ∩ family G M S X n y,
      AltReach G M 0 (family G M S X n y ∪ {y}) y z l) → ly ≤ l)
    (hle : ell G M S X n x + lx ≤ ell G M S X n y + ly) : False := by
  obtain ⟨z, ⟨hzx, hzy⟩, p, hp, e0, e1, hpF⟩ := h1
  have hDx := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n x
  have hDy := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n y
  have hxG : x ∉ family G M S X n y := fun h => H.tough_not_bothSet hx (H.claim_4_12 hy h)
  have hyF : y ∉ family G M S X n x := fun h => H.tough_not_bothSet hy (H.claim_4_12 hx h)
  have hin : ∀ i < lx, p i ∉ family G M S X n y := by
    intro i hi h
    refine h2 i hi ⟨p i, ⟨?_, h⟩, by
      have := hp.seg (i := 0) (j := i) (by omega) (by omega) (fun t _ ht => hpF t (by omega))
      rwa [e0] at this⟩
    rcases hpF i (by omega) with h' | h'
    · exact h'
    · exact absurd (h' ▸ h) hxG
  have hl0 : lx ≠ 0 := by
    rintro rfl
    rw [← e1, e0] at hzx
    exact IsDescendent.not_mem hDx hzx
  have hlodd : lx % 2 = 1 := by
    by_contra h
    have := hp.matched (i := lx-1) (by omega) (by omega)
    rw [show lx-1+1 = lx by omega, e1] at this
    exact hin (lx-1) (by omega) (H.family_partner hzy this.symm)
  obtain ⟨o, e, k1, k2, k3, k4, k5⟩ := hDy.2 z hzy
  have hly := h3 o ⟨z, ⟨hzx, hzy⟩, k3⟩
  have hP : AltReach G M 0 (({v | ∃ t ≤ lx, v = p t} ∩ X n) ∪ (family G M S X n y ∪ {y})) x y
      (lx + e) := by
    refine AltReach.glue (y := z) ⟨p, hp, e0, e1, fun i hi => ⟨⟨i, hi, rfl⟩, ?_⟩⟩
      (k4.rev.congr (by omega)) ?_
    · rcases hpF i hi with h | h
      · exact hDx.1 h
      · rw [h]; exact H.tailSet_sub hx.1
    · rintro v ⟨⟨t, ht, rfl⟩, -⟩ (h | h)
      · rcases Nat.lt_or_ge t lx with h7 | h7
        · exact absurd h (hin t h7)
        · rw [show t = lx by omega, e1]
      · exfalso
        rw [Set.mem_singleton_iff] at h
        rcases hpF t ht with h' | h'
        · exact hyF (h ▸ h')
        · exact hxy (h'.symm.trans h)
  obtain ⟨m1, m2, s, hs, m3⟩ := H.ell_spec hx.1
  obtain ⟨L, hL, hL2, hL3⟩ := lemma_4_13 (H.free s hs) m1 (by omega) m3 hP
  have hsub : X n ∪ (({v | ∃ t ≤ lx, v = p t} ∩ X n) ∪ (family G M S X n y ∪ {y})) ⊆ X (n+1) := by
    refine Set.Subset.trans ?_ (H.mono_succ n)
    rintro v (h | h | h | rfl)
    · exact h
    · exact h.2
    · exact hDy.1 h
    · exact H.tailSet_sub hy.1
  rcases hL3 with h | h
  · exact hx.2.2 ⟨L, by omega, hL2, s, hs, h.mono hsub⟩
  · exact hy.2.2 ⟨L, by omega, hL2, s, hs, h.mono hsub⟩

/-- **Claim 4.14**: families of different vertices are disjoint. -/
theorem claim_4_14 (hx : IsTough G M S X n x) (hy : IsTough G M S X n y) (hxy : x ≠ y) :
    Disjoint (family G M S X n x) (family G M S X n y) := by
  classical
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hDx := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n x
  have hDy := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n y
  have ex : ∃ l, ∃ z ∈ family G M S X n x ∩ family G M S X n y,
      AltReach G M 0 (family G M S X n x ∪ {x}) x z l := by
    obtain ⟨o, _, _, _, h, _⟩ := hDx.2 z hzx; exact ⟨o, z, ⟨hzx, hzy⟩, h⟩
  have ey : ∃ l, ∃ z ∈ family G M S X n x ∩ family G M S X n y,
      AltReach G M 0 (family G M S X n y ∪ {y}) y z l := by
    obtain ⟨o, _, _, _, h, _⟩ := hDy.2 z hzy; exact ⟨o, z, ⟨hzx, hzy⟩, h⟩
  rcases le_total (ell G M S X n x + Nat.find ex) (ell G M S X n y + Nat.find ey) with h | h
  · exact H.claim_4_14_aux hx hy hxy (Nat.find_spec ex) (fun l hl => Nat.find_min ex hl)
      (fun l hl => Nat.find_min' ey hl) h
  · refine H.claim_4_14_aux hy hx hxy.symm (lx := Nat.find ey) (ly := Nat.find ex) ?_ ?_ ?_ h
    · rw [Set.inter_comm]; exact Nat.find_spec ey
    · intro l hl; rw [Set.inter_comm]; exact Nat.find_min ey hl
    · intro l hl; rw [Set.inter_comm] at hl; exact Nat.find_min' ex hl

/-- **Corollary 4.15**: only one tough vertex is adjacent to a family. -/
theorem cor_4_15 (hx : IsTough G M S X n x) (hy : IsTough G M S X n y) (hz : z ∈ family G M S X n x)
    (hyz : G.Adj y z) : y = x := by
  by_contra h
  exact Set.disjoint_left.1 (H.claim_4_14 hx hy (Ne.symm h)) hz
    (H.claim_4_11 hy (H.claim_4_12 hx hz) hyz)

end Process
end CsokaLippner
