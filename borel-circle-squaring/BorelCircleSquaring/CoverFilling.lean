/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic

/-!
# Filling holes

Used in Theorem 5.5. `filling S` adds to a finite pattern `S` every point that cannot be joined,
outside `S`, to a fixed corner beyond its box. For `d ≥ 2` this amounts to adding the finite
components of the complement.
-/

@[expose] public noncomputable section

namespace MarksUnger

variable {d : ℕ}

/-- `x` and `y` are joined by a path inside `R`. -/
def PathIn (R : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : Prop :=
  ∃ (hx : x ∈ R) (hy : y ∈ R), ((latticeGraph d).induce R).Reachable ⟨x, hx⟩ ⟨y, hy⟩

lemma PathIn.refl {R : Set (Fin d → ℤ)} {x : Fin d → ℤ} (h : x ∈ R) : PathIn R x x :=
  ⟨h, h, SimpleGraph.Reachable.refl _⟩

lemma PathIn.symm {R : Set (Fin d → ℤ)} {x y : Fin d → ℤ} : PathIn R x y → PathIn R y x :=
  fun ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩

lemma PathIn.trans {R : Set (Fin d → ℤ)} {x y z : Fin d → ℤ} : PathIn R x y → PathIn R y z →
    PathIn R x z :=
  fun ⟨hx, _, h⟩ ⟨_, hz, h'⟩ => ⟨hx, hz, h.trans h'⟩

lemma PathIn.adj {R : Set (Fin d → ℤ)} {x y : Fin d → ℤ} (hx : x ∈ R) (hy : y ∈ R)
    (h : (latticeGraph d).Adj x y) : PathIn R x y :=
  ⟨hx, hy, SimpleGraph.Adj.reachable (show ((latticeGraph d).induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)⟩

/-- A straight path upwards in the coordinate `i`. -/
lemma pathIn_up {R : Set (Fin d → ℤ)} (z : Fin d → ℤ) (i : Fin d) (a : ℤ) (n : ℕ) :
    (∀ s, a ≤ s → s ≤ a + n → Function.update z i s ∈ R) →
      PathIn R (Function.update z i a) (Function.update z i (a + n)) := by
  induction n with
  | zero => intro h; simpa using PathIn.refl (h a le_rfl (by simp))
  | succ n ih =>
    intro h
    push_cast at h ⊢
    refine (ih fun s h1 h2 => h s h1 (by omega)).trans
      (PathIn.adj (h (a + n) (by omega) (by omega)) (h (a + (n + 1)) (by omega) le_rfl)
        ⟨fun e => ?_, fun j => ?_⟩)
    · have := congrFun e i
      simp at this
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]

lemma pathIn_line {R : Set (Fin d → ℤ)} (z : Fin d → ℤ) (i : Fin d) (a t : ℤ)
    (h : ∀ s ∈ Set.uIcc a t, Function.update z i s ∈ R) :
    PathIn R (Function.update z i a) (Function.update z i t) := by
  rcases le_total a t with h' | h'
  · obtain ⟨n, rfl⟩ := Int.le.dest h'
    exact pathIn_up z i a n fun s h1 h2 => h s (Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩))
  · obtain ⟨n, rfl⟩ := Int.le.dest h'
    exact (pathIn_up z i t n fun s h1 h2 => h s (Set.mem_uIcc.mpr (Or.inr ⟨h1, h2⟩))).symm

/-- Two points are joined inside `R` if `R` contains the box they span. -/
theorem pathIn_box {R : Set (Fin d → ℤ)} (z t : Fin d → ℤ)
    (h : ∀ y : Fin d → ℤ, (∀ i, y i ∈ Set.uIcc (z i) (t i)) → y ∈ R) : PathIn R z t := by
  classical
  suffices ∀ J : Finset (Fin d), PathIn R z (fun i => if i ∈ J then t i else z i) by
    simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using PathIn.refl (h z fun _ => Set.left_mem_uIcc)
  | insert a J ha ih =>
    refine ih.trans ?_
    set y : Fin d → ℤ := fun i => if i ∈ J then t i else z i with hy
    have e1 : Function.update y a (z a) = y := by
      have : y a = z a := by simp [hy, ha]
      rw [← this]; exact Function.update_eq_self _ _
    have e2 : Function.update y a (t a) = fun i => if i ∈ insert a J then t i else z i := by
      funext i
      rcases eq_or_ne i a with rfl | hi
      · simp
      · simp [hi, hy]
    have := pathIn_line (R := R) y a (z a) (t a) fun s hs => h _ fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simpa using hs
      · by_cases hJ : i ∈ J
        · simp [hi, hy, hJ]
        · simp [hi, hy, hJ]
    rwa [e1, e2] at this

/-- **Boxes (balls of the supremum norm) are connected.** -/
theorem box_connected (r : ℕ) (c : Fin d → ℤ) :
    ((latticeGraph d).induce {g : Fin d → ℤ | Near r (g - c)}).Connected := by
  have combine : ∀ z ∈ {g : Fin d → ℤ | Near r (g - c)}, PathIn {g : Fin d → ℤ | Near r (g - c)} z
      c := by
    intro z hz
    refine pathIn_box z c fun y hy i => ?_
    have h1 := abs_le.mp (hz i)
    have h2 := Set.mem_uIcc.mp (hy i)
    simp only [Pi.sub_apply] at h1 ⊢
    rw [abs_le]; omega
  have : Nonempty {g : Fin d → ℤ | Near r (g - c)} := ⟨⟨c, fun i => by simp⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨_, _, h⟩ := (combine x.1 x.2).trans (combine y.1 y.2).symm
  exact h

/-- Move the coordinates in `I` to the values `t`, if the others suffice to stay in `R`. -/
lemma pathIn_move {R : Set (Fin d → ℤ)} (t z : Fin d → ℤ) (I : Finset (Fin d))
    (h : ∀ y : Fin d → ℤ, (∀ i ∉ I, y i = z i) → y ∈ R) :
    PathIn R z (fun i => if i ∈ I then t i else z i) :=
  pathIn_box _ _ fun y hy => h y fun i hi => by simpa [hi] using hy i

/-- A bound for the coordinates of `S`. -/
def coordBound (S : Finset (Fin d → ℤ)) : ℤ := ∑ v ∈ S, ∑ i, |v i|

lemma le_coordBound {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ S) (i : Fin d) :
    |v i| ≤ coordBound S :=
  (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun v : Fin d → ℤ => ∑ i, |v i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)

/-- A corner outside the box of `S`. -/
def corner (S : Finset (Fin d → ℤ)) : Fin d → ℤ := fun _ => coordBound S + 1

/-- The points joined to the corner without touching `S`. -/
def exterior (S : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {v | PathIn (S : Set (Fin d → ℤ))ᶜ v (corner S)}

/-- Every point outside the box is exterior, if `d ≥ 2`. -/
lemma exterior_of_outside (hd : 2 ≤ d) {S : Finset (Fin d → ℤ)} {z : Fin d → ℤ} {a : Fin d}
    (ha : coordBound S < |z a|) : z ∈ exterior S := by
  classical
  have out : ∀ (y : Fin d → ℤ) (i : Fin d), coordBound S < |y i| → y ∈ (S : Set (Fin d → ℤ))ᶜ :=
    fun y i h hy => absurd (le_coordBound hy i) (not_le.mpr h)
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨b, hb⟩ := exists_ne a
  have h1 := pathIn_move (R := (S : Set (Fin d → ℤ))ᶜ) (corner S) z (Finset.univ.erase a)
    fun y hy => out y a (by rwa [hy a (by simp)])
  set y : Fin d → ℤ := fun i => if i ∈ Finset.univ.erase a then corner S i else z i with hy
  have hyb : y b = coordBound S + 1 := by simp [hy, hb, corner]
  have h2 := pathIn_move (R := (S : Set (Fin d → ℤ))ᶜ) (corner S) y {a}
    fun w hw => out w b (by
      rw [hw b (by simpa using hb), hyb]
      exact (lt_add_one _).trans_le (le_abs_self _))
  have e : (fun i => if i ∈ ({a} : Finset (Fin d)) then corner S i else y i) = corner S := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, hy]
  rw [e] at h2
  exact h1.trans h2

lemma holes_finite (hd : 2 ≤ d) (S : Finset (Fin d → ℤ)) : (exterior S)ᶜ.Finite := by
  refine (near_finite (d := d) (coordBound S).toNat).subset fun v hv i => ?_
  by_contra h
  refine hv (exterior_of_outside hd (a := i) ?_)
  have := Int.self_le_toNat (coordBound S)
  omega

open Classical in
/-- `S` with its holes filled. -/
def filling (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  if h : (exterior S)ᶜ.Finite then h.toFinset else S

lemma exterior_disj {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ S) : v ∉ exterior S :=
  fun ⟨h, _⟩ => h hv

/-- The exterior advances along edges that do not enter `S`. -/
lemma exterior_adj {S : Finset (Fin d → ℤ)} {v w : Fin d → ℤ} (hv : v ∉ S) (hw : w ∈ exterior S)
    (h : (latticeGraph d).Adj v w) : v ∈ exterior S :=
  (PathIn.adj hv (fun hw' => exterior_disj hw' hw) h).trans hw

theorem subset_filling (S : Finset (Fin d → ℤ)) : S ⊆ filling S := by
  intro v hv
  rw [filling]
  split_ifs with h
  · exact h.mem_toFinset.mpr (exterior_disj hv)
  · exact hv

theorem mem_filling (hd : 2 ≤ d) {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ filling S ↔ v ∉ exterior S := by
  rw [filling, dite_eq_left (holes_finite hd S), Set.Finite.mem_toFinset]; rfl

/-- The filling of a connected set is connected. -/
theorem filling_connected {S : Finset (Fin d → ℤ)}
    (hS : ((latticeGraph d).induce (S : Set (Fin d → ℤ))).Connected) :
    ((latticeGraph d).induce (filling S : Set (Fin d → ℤ))).Connected := by
  by_cases hf : (exterior S)ᶜ.Finite
  swap
  · have : filling S = S := by rw [filling, dite_eq_right hf]
    rwa [this]
  have mem : ∀ v, v ∈ filling S ↔ v ∉ exterior S := fun v => by
    rw [filling, dite_eq_left hf, Set.Finite.mem_toFinset]; rfl
  obtain ⟨⟨s, hs⟩⟩ := hS.nonempty
  have inside : ∀ a ∈ S, ∀ b ∈ S, PathIn (filling S : Set (Fin d → ℤ)) a b := fun a ha b hb =>
    ⟨subset_filling S ha, subset_filling S hb, (hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map
      (SimpleGraph.induceHomOfLE (latticeGraph d) (s := (S : Set (Fin d → ℤ)))
        (s' := (filling S : Set (Fin d → ℤ))) (fun _ h => subset_filling S h)).toHom⟩
  have reach : ∀ (x y : (Set.univ : Set (Fin d → ℤ))),
      ((latticeGraph d).induce Set.univ).Walk x y → y.1 ∈ S → x.1 ∈ filling S →
        PathIn (filling S : Set (Fin d → ℤ)) x.1 s := by
    intro x y p
    induction p with
    | nil => exact fun hy _ => inside _ hy _ hs
    | @cons x w y hxw p ih =>
      intro hy hx
      by_cases hxS : x.1 ∈ S
      · exact inside _ hxS _ hs
      have hw : w.1 ∈ filling S := (mem _).mpr fun hw =>
        (mem _).mp hx (exterior_adj hxS hw hxw)
      exact (PathIn.adj hx hw hxw).trans (ih hy hw)
  have combine : ∀ x ∈ filling S, PathIn (filling S : Set (Fin d → ℤ)) x s := by
    intro x hx
    have h := pathIn_move (R := (Set.univ : Set (Fin d → ℤ))) s x Finset.univ fun _ _ => trivial
    simp only [Finset.mem_univ, ite_true] at h
    obtain ⟨h1, h2, ⟨p⟩⟩ := h
    exact reach _ _ p hs hx
  have : Nonempty (filling S : Set (Fin d → ℤ)) := ⟨⟨s, subset_filling S hs⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨_, _, h⟩ := (combine x.1 x.2).trans (combine y.1 y.2).symm
  exact h

/-- The complement of the filling is connected, if `d ≥ 2`. -/
theorem filling_coconnected (hd : 2 ≤ d) (S : Finset (Fin d → ℤ)) :
    ((latticeGraph d).induce (filling S : Set (Fin d → ℤ))ᶜ).Preconnected := by
  have mem : ∀ v, v ∈ (filling S : Set (Fin d → ℤ))ᶜ ↔ v ∈ exterior S := fun v => by
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_filling hd, not_not]
  have key : ∀ (x y : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ))),
      ((latticeGraph d).induce (S : Set (Fin d → ℤ))ᶜ).Walk x y → y.1 ∈ exterior S →
        PathIn (filling S : Set (Fin d → ℤ))ᶜ x.1 y.1 := by
    intro x y p
    induction p with
    | nil => exact fun hy => PathIn.refl ((mem _).mpr hy)
    | @cons x w y hxw p ih =>
      intro hy
      have h := ih hy
      have hx := exterior_adj x.2 ((mem _).mp h.1) hxw
      exact (PathIn.adj ((mem _).mpr hx) h.1 hxw).trans h
  have combine : ∀ x ∈ exterior S, PathIn (filling S : Set (Fin d → ℤ))ᶜ x (corner S) := by
    rintro x ⟨h1, h2, ⟨p⟩⟩
    exact key _ _ p (PathIn.refl h2)
  intro x y
  obtain ⟨_, _, h⟩ := (combine x.1 ((mem _).mp x.2)).trans (combine y.1 ((mem _).mp y.2)).symm
  exact h

/-- The boundary of the filling is part of the original one. -/
theorem boundary_filling (S : Finset (Fin d → ℤ)) : BoundaryVertices (filling S) ⊆ BoundaryVertices
    S := by
  by_cases hf : (exterior S)ᶜ.Finite
  swap
  · have : filling S = S := by rw [filling, dite_eq_right hf]
    rw [this]
  have mem : ∀ v, v ∈ filling S ↔ v ∉ exterior S := fun v => by
    rw [filling, dite_eq_left hf, Set.Finite.mem_toFinset]; rfl
  -- an edge leaving the filling leaves `S`
  have key : ∀ x y, (latticeGraph d).Adj x y → x ∈ filling S → y ∉ filling S → x ∈ S ∧ y ∉ S := by
    intro x y h hx hy
    refine ⟨?_, fun h => hy (subset_filling S h)⟩
    by_contra hxS
    exact (mem x).mp hx (exterior_adj hxS (by simpa [mem] using hy) h)
  rintro v ⟨p, hp, hv⟩
  have hne : v ≠ v + p := fun e => hv (e ▸ Iff.rfl)
  have a : (latticeGraph d).Adj v (v + p) := ⟨hne, by simpa using hp⟩
  refine ⟨p, hp, fun e => ?_⟩
  by_cases h1 : v ∈ filling S
  · have := key _ _ a h1 fun h2 => hv ⟨fun _ => h2, fun _ => h1⟩
    exact this.2 (e.mp this.1)
  · have h2 : v + p ∈ filling S := by
      by_contra h2; exact hv ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have := key _ _ a.symm h2 h1
    exact this.2 (e.mpr this.1)

end MarksUnger
