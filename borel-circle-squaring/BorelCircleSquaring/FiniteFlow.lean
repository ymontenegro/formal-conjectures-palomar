/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Finite flows and connected boundaries

The finite part of §5: the boundary of a connected set with connected complement in `ℤᵈ` is
connected through triangles (Timár's lemma for this graph), and rounding on finite graphs.
-/

@[expose] public noncomputable section

open Finset
namespace MarksUnger

variable {d : ℕ}

/-- Adjacency in the graph: supremum norm at most 1. -/
def IsStep (v : Fin d → ℤ) : Prop := ∀ i, |v i| ≤ 1

section Exactness
variable {A : Type*} [AddCommGroup A]

/-- `c` is closed on triangles. -/
def TriangleClosed (c : (Fin d → ℤ) → (Fin d → ℤ) → A) : Prop :=
  ∀ x a b, IsStep a → IsStep b → IsStep (a + b) → c x (x + a) + c (x + a) (x + a + b) =
      c x (x + a + b)

variable {c : (Fin d → ℤ) → (Fin d → ℤ) → A}

lemma isStep_zero : IsStep (0 : Fin d → ℤ) := fun i => by simp

lemma TriangleClosed.diag (h : TriangleClosed c) (x) : c x x = 0 := by
  have := h x 0 0 isStep_zero isStep_zero (by simpa using isStep_zero)
  simpa using this

lemma isStep_single (i : Fin d) {t : ℤ} (ht : |t| ≤ 1) : IsStep (Pi.single i t) := fun j => by
  rcases eq_or_ne j i with rfl | h
  · simpa using ht
  · simp [h]

/-- Transport in the direction `i`. -/
def transport (c : (Fin d → ℤ) → (Fin d → ℤ) → A) (i : Fin d) : Equiv.Perm ((Fin d → ℤ) × A) where
  toFun p := (p.1 + Pi.single i 1, p.2 + c p.1 (p.1 + Pi.single i 1))
  invFun p := (p.1 - Pi.single i 1, p.2 - c (p.1 - Pi.single i 1) p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma transport_comm (h : TriangleClosed c) {i j : Fin d} (hij : i ≠ j) :
    Commute (transport c i) (transport c j) := by
  have p1 := isStep_single (d := d) i (t := 1) (by simp)
  have p2 := isStep_single (d := d) j (t := 1) (by simp)
  have p3 : IsStep (Pi.single i 1 + Pi.single j 1 : Fin d → ℤ) := fun l => by
    rcases eq_or_ne l i with rfl | h1
    · simp [hij]
    · rcases eq_or_ne l j with rfl | h2 <;> simp [*]
  refine Equiv.ext fun p => Prod.ext ?_ ?_
  · simp [transport, add_right_comm]
  · have e1 := h p.1 _ _ p1 p2 p3
    have e2 := h p.1 _ _ p2 p1 (by rwa [add_comm])
    simp only [Equiv.Perm.coe_mul, Function.comp, transport, Equiv.coe_fn_mk]
    rw [add_assoc p.2, add_assoc p.2, e2, e1, add_right_comm p.1]

/-- Every 1-cochain of `ℤᵈ` that is closed on triangles is exact. -/
theorem exists_potential (h : TriangleClosed c) : ∃ g : (Fin d → ℤ) → A, ∀ x a, IsStep a →
    c x (x + a) = g (x + a) - g x := by
  classical
  let ϕ : ∀ i : Fin d, Multiplicative ℤ →* Equiv.Perm ((Fin d → ℤ) × A) :=
    fun i => zpowersHom _ (transport c i)
  have hc : Pairwise fun i j => ∀ x y, Commute (ϕ i x) (ϕ j y) := fun i j hij x y => by
    simp only [ϕ, zpowersHom_apply]
    exact (transport_comm h hij).zpow_zpow _ _
  let Ψ := MonoidHom.noncommPiCoprod ϕ hc
  let act : (Fin d → ℤ) → Equiv.Perm ((Fin d → ℤ) × A) :=
    fun x => Ψ fun i => Multiplicative.ofAdd (x i)
  have hact : ∀ x i, act (x + Pi.single i 1) = transport c i * act x := fun x i => by
    have e : (fun j => Multiplicative.ofAdd ((x + Pi.single i 1 : Fin d → ℤ) j)) =
        Pi.mulSingle i (Multiplicative.ofAdd (1:ℤ)) * fun j => Multiplicative.ofAdd (x j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [mul_comm]
      · simp [hj]
    simp only [act]
    rw [e, map_mul]
    congr 1
    simp [Ψ, MonoidHom.noncommPiCoprod_mulSingle, ϕ]
  let g0 : (Fin d → ℤ) → (Fin d → ℤ) × A := fun x => act x (0, 0)
  have step : ∀ x i, g0 (x + Pi.single i 1) =
      ((g0 x).1 + Pi.single i 1, (g0 x).2 + c (g0 x).1 ((g0 x).1 + Pi.single i 1)) :=
    fun x i => by simp only [g0, hact]; rfl
  have hfst : ∀ x, (g0 x).1 = x := by
    -- the difference is invariant under every basis vector
    have inv : ∀ x i, (g0 (x + Pi.single i 1)).1 - (x + Pi.single i 1) = (g0 x).1 - x :=
      fun x i => by rw [step]; simp
    have invz : ∀ (i : Fin d) (n : ℤ) x, (g0 (x + Pi.single i n)).1 - (x + Pi.single i n) =
        (g0 x).1 - x := by
      intro i n
      induction n using Int.induction_on with
      | zero => intro x; simp
      | succ n ih => intro x; rw [Pi.single_add, ← add_assoc, inv, ih]
      | pred n ih =>
        intro x
        have := inv (x + Pi.single i (-(n:ℤ) - 1)) i
        rw [add_assoc, ← Pi.single_add, sub_add_cancel, ih] at this
        exact this.symm
    have all : ∀ (s : Finset (Fin d)) (x : Fin d → ℤ),
        (g0 (∑ i ∈ s, Pi.single i (x i))).1 - ∑ i ∈ s, Pi.single i (x i) = (g0 0).1 - 0 := by
      intro s x
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, add_comm, invz, ih]
    intro x
    have := all Finset.univ x
    rw [Finset.univ_sum_single] at this
    have h0 : (g0 0).1 = 0 := by
      have : (fun i : Fin d => Multiplicative.ofAdd ((0 : Fin d → ℤ) i)) = 1 := rfl
      simp only [g0, act, this, map_one]; rfl
    rw [h0, sub_zero] at this
    exact sub_eq_zero.mp this
  have b1 : ∀ x i, c x (x + Pi.single i 1) = (g0 (x + Pi.single i 1)).2 - (g0 x).2 :=
    fun x i => by rw [step, hfst]; simp
  have b2 : ∀ x i (t : ℤ), |t| ≤ 1 →
      c x (x + Pi.single i t) = (g0 (x + Pi.single i t)).2 - (g0 x).2 := by
    intro x i t ht
    have : t = 0 ∨ t = 1 ∨ t = -1 := by rw [abs_le] at ht; omega
    rcases this with rfl | rfl | rfl
    · simp [h.diag]
    · exact b1 x i
    · have e := h (x + Pi.single i (-1)) (Pi.single i 1) (Pi.single i (-1))
        (isStep_single i (by simp)) (isStep_single i (by simp))
        (by rw [← Pi.single_add]; simpa using isStep_zero)
      have k := b1 (x + Pi.single i (-1)) i
      have hx : x + Pi.single i (-1) + Pi.single i 1 = x := by
        rw [add_assoc, ← Pi.single_add]; simp
      rw [hx] at e k
      rw [h.diag, k] at e
      rw [eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨fun x => (g0 x).2, fun x a ha => ?_⟩
  have key : ∀ s : Finset (Fin d), c x (x + ∑ i ∈ s, Pi.single i (a i)) =
      (g0 (x + ∑ i ∈ s, Pi.single i (a i))).2 - (g0 x).2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h.diag]
    | insert i s hi ih =>
      have pc : ∀ s : Finset (Fin d), IsStep (∑ i ∈ s, Pi.single i (a i) : Fin d → ℤ) := by
        intro s j
        rw [Finset.sum_apply, Finset.sum_pi_single]
        split_ifs
        · exact ha j
        · simp
      have hs : ∑ j ∈ insert i s, (Pi.single j (a j) : Fin d → ℤ) =
          ∑ j ∈ s, Pi.single j (a j) + Pi.single i (a i) := by
        rw [Finset.sum_insert hi, add_comm]
      have e := h x _ _ (pc s) (isStep_single i (ha i)) (by rw [← hs]; exact pc _)
      rw [hs, ← add_assoc, ← e, ih, b2 _ _ _ (ha i)]
      abel
  simpa [Finset.univ_sum_single] using key Finset.univ

end Exactness

/-- The graph on `ℤᵈ` whose edges have norm 1. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := x ≠ y ∧ IsStep (y - x)
  symm := ⟨fun x y h => ⟨h.1.symm, fun i => by have := h.2 i; simpa [abs_sub_comm] using this⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- **Connected boundary.** If `S` and its complement are connected, a nonempty symmetric family `E`
of boundary edges that is closed under passing through triangles is the whole boundary. -/
theorem boundary_connected {S : Set (Fin d → ℤ)} (h1 : ((latticeGraph d).induce S).Preconnected)
    (h2 : ((latticeGraph d).induce Sᶜ).Preconnected) {E : (Fin d → ℤ) → (Fin d → ℤ) → Prop}
    (hsymm : ∀ x y, E x y → E y x)
    (hE : ∀ x y, E x y → (latticeGraph d).Adj x y ∧ ¬ (x ∈ S ↔ y ∈ S))
    (htri : ∀ x y z, E x y → (latticeGraph d).Adj x z → (latticeGraph d).Adj y z →
        ¬ (x ∈ S ↔ z ∈ S) → E x z)
    {x₀ y₀ : Fin d → ℤ} (h0 : E x₀ y₀) {x y : Fin d → ℤ} (hxy : (latticeGraph d).Adj x y)
    (hb : ¬ (x ∈ S ↔ y ∈ S)) : E x y := by
  classical
  let c : (Fin d → ℤ) → (Fin d → ℤ) → ZMod 2 := fun x y => if E x y then 1 else 0
  have cs : ∀ x y, c x y = c y x := fun x y => by
    simp only [c]; congr 1; exact propext ⟨hsymm x y, hsymm y x⟩
  have c0 : ∀ x y, (x ∈ S ↔ y ∈ S) → c x y = 0 := fun x y h => ite_eq_right fun h' =>
      (hE _ _ h').2 h
  have two : ∀ t : ZMod 2, t + t = 0 := by decide
  -- in a triangle whose vertex `x` is separated, the two boundary edges go together
  have ct : ∀ x y z, (latticeGraph d).Adj x y → (latticeGraph d).Adj x z → (latticeGraph d).Adj y z
      →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → c x y = c x z := fun x y z a1 a2 a3 b1 b2 => by
    simp only [c]; congr 1
    exact propext ⟨fun h => htri x y z h a2 a3 b2, fun h => htri x z y h a1 a3.symm b1⟩
  have hc : TriangleClosed c := by
    intro x a b ha hb hab
    set y := x + a with hy
    set z := y + b with hz
    have ay : x ≠ y → (latticeGraph d).Adj x y := fun h => ⟨h, by simpa [hy] using ha⟩
    have az : y ≠ z → (latticeGraph d).Adj y z := fun h => ⟨h, by simpa [hz] using hb⟩
    have axz : x ≠ z → (latticeGraph d).Adj x z := fun h => ⟨h, by
      have : z - x = a + b := by rw [hz, hy]; abel
      rwa [this]⟩
    have hd : ∀ w, c w w = 0 := fun w => c0 w w Iff.rfl
    by_cases e1 : x = y
    · rw [← e1, hd, zero_add]
    by_cases e2 : y = z
    · rw [← e2, hd, add_zero]
    by_cases e3 : x = z
    · rw [← e3, hd, cs y x, two]
    have A1 := ay e1; have A2 := az e2; have A3 := axz e3
    by_cases s1 : (x ∈ S ↔ y ∈ S) <;> by_cases s2 : (y ∈ S ↔ z ∈ S)
    · rw [c0 _ _ s1, c0 _ _ s2, c0 _ _ (s1.trans s2), add_zero]
    · have s3 : ¬ (x ∈ S ↔ z ∈ S) := fun h => s2 (s1.symm.trans h)
      rw [c0 _ _ s1, zero_add, cs y z, cs x z]
      exact ct z y x A2.symm A3.symm A1.symm (fun h => s2 h.symm) fun h => s3 h.symm
    · have s3 : ¬ (x ∈ S ↔ z ∈ S) := fun h => s1 (h.trans s2.symm)
      rw [c0 _ _ s2, add_zero]
      exact ct x y z A1 A3 A2 s1 s3
    · have s3 : (x ∈ S ↔ z ∈ S) := by tauto
      rw [c0 _ _ s3, cs x y, ct y x z A1.symm A2 A3 (fun h => s1 h.symm) s2, two]
  obtain ⟨g, hg⟩ := exists_potential hc
  have hg' : ∀ {x y}, (latticeGraph d).Adj x y → c x y = g y - g x := fun {x y} h => by
    have := hg x (y - x) h.2; simpa using this
  have const : ∀ (R : Set (Fin d → ℤ)), (∀ x ∈ R, ∀ y ∈ R, (x ∈ S ↔ y ∈ S)) →
      ((latticeGraph d).induce R).Preconnected → ∀ x ∈ R, ∀ y ∈ R, g x = g y := by
    intro R hR hp x hx y hy
    obtain ⟨w⟩ := hp ⟨x, hx⟩ ⟨y, hy⟩
    have : ∀ {p q : R}, ((latticeGraph d).induce R).Walk p q → g p = g q := by
      intro p q w
      induction w with
      | nil => rfl
      | @cons p q r a _ ih =>
        have e := hg' (x := p) (y := q) a
        rw [c0 _ _ (hR _ p.2 _ q.2)] at e
        rw [← ih]; exact (sub_eq_zero.mp e.symm).symm
    exact this w
  have k1 := const S (fun x hx y hy => by simp [hx, hy]) h1
  have k2 := const Sᶜ (fun x hx y hy => by simp [show x ∉ S from hx, show y ∉ S from hy]) h2
  have differ : ∀ a ∈ S, ∀ b ∉ S, ∀ a' ∈ S, ∀ b' ∉ S, (latticeGraph d).Adj a b →
      (latticeGraph d).Adj a' b' →
      E a b → E a' b' := by
    intro a ha b hb a' ha' b' hb' h h' hab
    have e1 := hg' h; have e2 := hg' h'
    rw [k1 a ha a' ha', k2 b hb b' hb', ← e2] at e1
    by_contra hn
    simp [c, hab, hn] at e1
  have h0' := hE _ _ h0
  by_cases a : x₀ ∈ S <;> by_cases b : x ∈ S
  · exact differ _ a _ (by tauto) _ b _ (by tauto) h0'.1 hxy h0
  · exact hsymm _ _ (differ _ a _ (by tauto) y (by tauto) x b h0'.1 hxy.symm h0)
  · exact differ y₀ (by tauto) x₀ a _ b _ (by tauto) h0'.1.symm hxy (hsymm _ _ h0)
  · exact hsymm _ _ (differ y₀ (by tauto) x₀ a y (by tauto) x b h0'.1.symm hxy.symm (hsymm _ _ h0))

/-- **Rounding on a connected graph.** Real weights with integer sum become integers by moving at
most 1 along each edge. -/
theorem exists_rounding {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hH : H.Connected)
    (t : V → ℝ) (ht : ∃ m : ℤ, ∑ v, t v = m) :
    ∃ θ : V → V → ℝ, (∀ v w, θ v w = -θ w v) ∧ (∀ v w, ¬ H.Adj v w → θ v w = 0) ∧
      (∀ v w, |θ v w| ≤ 1) ∧ ∀ v, ∃ m : ℤ, t v + ∑ w, θ v w = m := by
  suffices ∀ (n : ℕ) (s : Finset V), s.card = n → (H.induce (s : Set V)).Connected →
      ∀ t : V → ℝ, (∃ m : ℤ, ∑ v ∈ s, t v = m) →
      ∃ θ : V → V → ℝ, (∀ v w, θ v w = -θ w v) ∧ (∀ v w, ¬ H.Adj v w → θ v w = 0) ∧
        (∀ v w, |θ v w| ≤ 1) ∧ (∀ v w, v ∉ s → θ v w = 0) ∧
        ∀ v ∈ s, ∃ m : ℤ, t v + ∑ w, θ v w = m by
    have hc : (H.induce ((Finset.univ : Finset V) : Set V)).Connected := by
      rw [Finset.coe_univ]
      exact (SimpleGraph.induceUnivIso H).connected_iff.mpr hH
    obtain ⟨θ, a, b, c, _, e⟩ := this _ Finset.univ rfl hc t ht
    exact ⟨θ, a, b, c, fun v => e v (Finset.mem_univ v)⟩
  intro n
  induction n with
  | zero =>
    intro s hs hc
    obtain ⟨⟨v, hv⟩⟩ := hc.nonempty
    simp [Finset.card_eq_zero.mp hs] at hv
  | succ n ih =>
    intro s hs hc t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨0, by simp, by simp, by simp, by simp, by simpa using ht⟩
    have : Nontrivial (s : Set V) := by
      have : 1 < s.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
    obtain ⟨⟨v, hv⟩, hv'⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hv : v ∈ s := hv
    -- `s \ {v}` is still connected
    have hc' : (H.induce ((s.erase v : Finset V) : Set V)).Connected := by
      refine (SimpleGraph.Iso.connected_iff ?_).mp hv'
      refine ⟨⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩, fun x => rfl, fun x => rfl⟩, Iff.rfl⟩
      · have h1 := x.1.2; have h2 := x.2
        simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨h1, fun h => h2 (Subtype.ext h)⟩
      · have := x.2; simp only [Finset.coe_erase, Set.mem_sdiff] at this; exact this.1
      · intro h
        have := x.2; simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at this
        exact this.2 (congrArg Subtype.val h)
    -- a neighbour of `v` inside `s`
    obtain ⟨⟨w, hw⟩, hvw⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
    have hvw : H.Adj v w := hvw
    have hw : w ∈ s := hw
    have hne : v ≠ w := hvw.ne
    set r := Int.fract (t v) with hr
    have hwe : w ∈ s.erase v := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
    obtain ⟨θ, a1, a2, a3, a4, a5⟩ := ih (s.erase v) (by rw [Finset.card_erase_of_mem hv, hs]; rfl)
      hc' (fun x => t x + if x = w then r else 0) (by
        obtain ⟨m, hm⟩ := ht
        refine ⟨m - ⌊t v⌋, ?_⟩
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (s.erase v) w, ite_eq_left hwe]
        have := Finset.add_sum_erase s t hv
        have h2 := Int.floor_add_fract (t v)
        push_cast; linarith)
    have hθv : ∀ x, θ v x = 0 := fun x => a4 v x (Finset.notMem_erase v s)
    have hθv' : ∀ x, θ x v = 0 := fun x => by rw [a1, hθv, neg_zero]
    let η : V → V → ℝ := fun x y => (if x = w ∧ y = v then r else 0) - if x = v ∧ y =
        w then r else 0
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hr1 : r < 1 := Int.fract_lt_one _
    refine ⟨fun x y => θ x y + η x y, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [η]
      have e1 : (if x = w ∧ y = v then r else 0) = if y = v ∧ x = w then r else 0 :=
        if_congr and_comm rfl rfl
      have e2 : (if x = v ∧ y = w then r else 0) = if y = w ∧ x = v then r else 0 :=
        if_congr and_comm rfl rfl
      rw [a1 x y, e1, e2]; ring
    · intro x y h
      have h1 : ¬ (x = w ∧ y = v) := by rintro ⟨rfl, rfl⟩; exact h hvw.symm
      have h2 : ¬ (x = v ∧ y = w) := by rintro ⟨rfl, rfl⟩; exact h hvw
      simp [η, h1, h2, a2 x y h]
    · intro x y
      by_cases h1 : x = w ∧ y = v
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [η, hθv', and_self, ite_true, hne.symm, false_and, ite_false]
        rw [abs_le]; constructor <;> linarith
      by_cases h2 : x = v ∧ y = w
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [η, hθv, and_self, ite_true, hne, false_and, ite_false]
        rw [abs_le]; constructor <;> linarith
      · simpa [η, h1, h2] using a3 x y
    · intro x y hx
      have h1 : ¬ (x = w ∧ y = v) := by rintro ⟨rfl, _⟩; exact hx hw
      have h2 : ¬ (x = v ∧ y = w) := by rintro ⟨rfl, _⟩; exact hx hv
      simp [η, h1, h2, a4 x y fun h => hx (Finset.mem_of_mem_erase h)]
    · intro x hx
      have hη : ∑ y, η x y = (if x = w then r else 0) - if x = v then r else 0 := by
        simp only [η, Finset.sum_sub_distrib]
        congr 1
        · by_cases h : x = w <;> simp [h]
        · by_cases h : x = v <;> simp [h]
      rw [Finset.sum_add_distrib, hη]
      by_cases h : x = v
      · subst h
        refine ⟨⌊t x⌋, ?_⟩
        have h2 := Int.floor_add_fract (t x)
        simp only [hθv, Finset.sum_const_zero, hne, ite_false, ite_true]
        linarith
      · obtain ⟨m, hm⟩ := a5 x (Finset.mem_erase.mpr ⟨h, hx⟩)
        refine ⟨m, ?_⟩
        rw [← hm]; simp only [h, ite_false]; ring

/-! ### The integral flow theorem, finite case -/

section Integrality
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered pairs traversed by a walk. -/
def walkPairs {F : SimpleGraph V} {u v : V} (p : F.Walk u v) : List (V × V) :=
    p.darts.map (·.toProd)

omit [Fintype V] in
lemma walkPairs_count {F : SimpleGraph V} {u v : V} (p : F.Walk u v) {x y : V} (h : x ≠ y) :
    (walkPairs p).count (x, y) + (walkPairs p).count (y, x) = p.edges.count s(x, y) := by
  induction p with
  | nil => simp [walkPairs]
  | @cons a b c hab p ih =>
    simp only [walkPairs, SimpleGraph.Walk.darts_cons, List.map_cons, SimpleGraph.Walk.edges_cons,
      List.count_cons] at ih ⊢
    rw [← ih]
    have e : (s(a, b) == s(x, y)) = ((a, b) == (x, y) || (a, b) == (y, x)) := by
      rw [Bool.eq_iff_iff]; simp
    rw [e]
    by_cases h1 : (a, b) = (x, y) <;> by_cases h2 : (a, b) = (y, x)
    · exact absurd (Prod.ext_iff.mp (h1.symm.trans h2)).1 h
    all_goals simp [h1, h2, h, h.symm]
    all_goals omega

lemma walkPairs_div {F : SimpleGraph V} {u v : V} (p : F.Walk u v) (x : V) :
    ∑ y, (((walkPairs p).count (x, y) : ℤ) - (walkPairs p).count (y, x)) =
      (if x = u then 1 else 0) - if x = v then 1 else 0 := by
  induction p with
  | nil => simp [walkPairs]
  | @cons a b c hab p ih =>
    have e : ∀ y, (((walkPairs (SimpleGraph.Walk.cons hab p)).count (x, y) : ℤ) -
        (walkPairs (SimpleGraph.Walk.cons hab p)).count (y, x)) =
        (((walkPairs p).count (x, y) : ℤ) - (walkPairs p).count (y, x)) +
          ((if a = x ∧ b = y then 1 else 0) - if a = y ∧ b = x then 1 else 0) := by
      intro y
      simp only [walkPairs, SimpleGraph.Walk.darts_cons, List.map_cons, List.count_cons, beq_iff_eq,
        Prod.mk.injEq]
      push_cast; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ih, Finset.sum_sub_distrib]
    have e1 : ∑ y, (if a = x ∧ b = y then (1:ℤ) else 0) = if x = a then 1 else 0 := by
      by_cases h : a = x
      · simp [h]
      · simp [h, Ne.symm h]
    have e2 : ∑ y, (if a = y ∧ b = x then (1:ℤ) else 0) = if x = b then 1 else 0 := by
      by_cases h : b = x
      · simp [h]
      · simp [h, Ne.symm h]
    rw [e1, e2]; ring

/-- The fractional arcs. -/
def fractionalGraph (ψ : V → V → ℝ) (ha : ∀ x y, ψ x y = -ψ y x) : SimpleGraph V where
  Adj x y := ¬ ∃ m : ℤ, ψ x y = m
  symm := ⟨fun x y h ⟨m, hm⟩ => h ⟨-m, by rw [ha, hm]; simp⟩⟩
  loopless := ⟨fun x h => h ⟨0, by have := ha x x; simp; linarith⟩⟩

lemma fractional_cycle (ψ : V → V → ℝ) (ha : ∀ x y, ψ x y = -ψ y x)
    (hd : ∀ x, ∃ m : ℤ, ∑ y, ψ x y = m) {x y : V} (hxy : (fractionalGraph ψ ha).Adj x y) :
    ¬ (fractionalGraph ψ ha).IsAcyclic := by
  classical
  intro hac
  set F := fractionalGraph ψ ha
  let C := F.connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  have hy : y ∈ C.supp := by
    change F.connectedComponentMk y = C
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm
  have ht : (F.induce C.supp).IsTree := ⟨C.connected_toSimpleGraph, hac.induce _⟩
  have : Nontrivial C.supp := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy.ne (congrArg Subtype.val h)⟩
  obtain ⟨⟨v, hv⟩, h1⟩ := ht.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at h1
  obtain ⟨⟨w, hw⟩, hvw, huniq⟩ := h1
  have hvw : F.Adj v w := hvw
  have hz : ∀ z, z ≠ w → ∃ m : ℤ, ψ v z = m := fun z hz => by
    by_contra hn
    have hn' : F.Adj v z := hn
    have hzC : z ∈ C.supp := by
      change F.connectedComponentMk z = C
      rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hn']; exact hv
    exact hz (congrArg Subtype.val (huniq ⟨z, hzC⟩ hn'))
  choose! m hm using hz
  obtain ⟨M, hM⟩ := hd v
  refine hvw ⟨M - ∑ z ∈ Finset.univ.erase w, m z, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hM
  have : ∑ z ∈ Finset.univ.erase w, ψ v z = ∑ z ∈ Finset.univ.erase w, (m z : ℝ) :=
    Finset.sum_congr rfl fun z hz => hm z (Finset.ne_of_mem_erase hz)
  push_cast; linarith

/-- **Integral flow (Corollary 5.2, on finite graphs).** A real flow with integer divergence rounds
to an integral one with the same divergence, between the floor and the ceiling of each value. -/
theorem exists_integral_flow (φ : V → V → ℝ) (ha : ∀ x y, φ x y = -φ y x)
    (hd : ∀ x, ∃ m : ℤ, ∑ y, φ x y = m) :
    ∃ ψ : V → V → ℤ, (∀ x y, ψ x y = -ψ y x) ∧
      (∀ x y, ⌊φ x y⌋ ≤ ψ x y ∧ ψ x y ≤ ⌈φ x y⌉) ∧
      ∀ x, ∑ y, (ψ x y : ℝ) = ∑ y, φ x y := by
  classical
  suffices ∀ (n : ℕ) (ψ : V → V → ℝ), (∀ x y, ψ x y = -ψ y x) →
      (∀ x y, (⌊φ x y⌋ : ℝ) ≤ ψ x y ∧ ψ x y ≤ ⌈φ x y⌉) → (∀ x, ∑ y, ψ x y = ∑ y, φ x y) →
      (Finset.univ.filter fun q : V × V => ¬ ∃ m : ℤ, ψ q.1 q.2 = m).card = n →
      ∃ ψ : V → V → ℤ, (∀ x y, ψ x y = -ψ y x) ∧ (∀ x y, ⌊φ x y⌋ ≤ ψ x y ∧ ψ x y ≤ ⌈φ x y⌉) ∧
        ∀ x, ∑ y, (ψ x y : ℝ) = ∑ y, φ x y from
    this _ φ ha (fun x y => ⟨Int.floor_le _, Int.le_ceil _⟩) (fun _ => rfl) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ψ a b c hn
  by_cases hall : ∀ x y, ∃ m : ℤ, ψ x y = m
  · choose m hm using hall
    refine ⟨m, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
    · have := a x y; rw [hm, hm] at this; exact_mod_cast this
    · have := b x y; rw [hm] at this; exact_mod_cast this
    · simp_rw [← hm]; exact c x
  push Not at hall
  obtain ⟨x₀, y₀, h₀⟩ := hall
  have h₀' : (fractionalGraph ψ a).Adj x₀ y₀ := fun ⟨m, hm⟩ => h₀ m hm
  have hcyc := fractional_cycle ψ a (fun x => by rw [c]; exact hd x) h₀'
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hcyc
  obtain ⟨u, p, hp⟩ := hcyc
  let D : V → V → ℤ := fun x y => (walkPairs p).count (x, y) - (walkPairs p).count (y, x)
  have Da : ∀ x y, D x y = -D y x := fun x y => by simp [D]
  have Dadj : ∀ x y, D x y ≠ 0 → (fractionalGraph ψ a).Adj x y := by
    intro x y h
    have : (x, y) ∈ walkPairs p ∨ (y, x) ∈ walkPairs p := by
      by_contra hh
      push Not at hh
      exact h (by simp [D, List.count_eq_zero_of_not_mem hh.1, List.count_eq_zero_of_not_mem hh.2])
    rcases this with h | h
    · obtain ⟨e, _, he⟩ := List.mem_map.mp h
      have := e.adj; rw [show e.toProd.1 = x by rw [he], show e.toProd.2 = y by rw [he]] at this
      exact this
    · obtain ⟨e, _, he⟩ := List.mem_map.mp h
      have := e.adj; rw [show e.toProd.1 = y by rw [he], show e.toProd.2 = x by rw [he]] at this
      exact this.symm
  have Dle : ∀ x y, x ≠ y → (walkPairs p).count (x, y) + (walkPairs p).count (y, x) ≤ 1 :=
      fun x y h => by
    rw [walkPairs_count p h]; exact List.nodup_iff_count_le_one.mp hp.isTrail.edges_nodup _
  have D1 : ∀ x y, |D x y| ≤ 1 := fun x y => by
    by_cases h : x = y
    · subst h; simp [D]
    · have := Dle x y h; simp only [D]; rw [abs_le]; omega
  have Dd : ∀ x, ∑ y, D x y = 0 := fun x => by rw [walkPairs_div p x]; ring
  -- positive arcs of the cycle
  let P : Finset (V × V) := Finset.univ.filter fun q => D q.1 q.2 = 1
  have hP : P.Nonempty := by
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | @cons _ w _ huw p =>
      refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have h1 := Dle u w huw.ne
      have h2 : 1 ≤ (walkPairs (SimpleGraph.Walk.cons huw p)).count (u, w) :=
        List.count_pos_iff.mpr (by simp [walkPairs])
      simp only [D]; omega
  obtain ⟨q, hq, hmin⟩ := P.exists_min_image (fun q => ⌈ψ q.1 q.2⌉ - ψ q.1 q.2) hP
  set t : ℝ := ⌈ψ q.1 q.2⌉ - ψ q.1 q.2 with ht
  have hqD : D q.1 q.2 = 1 := (Finset.mem_filter.mp hq).2
  have t0 : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  let ψ' : V → V → ℝ := fun x y => ψ x y + t * D x y
  have tri : ∀ x y, D x y = 0 ∨ D x y = 1 ∨ D x y = -1 := fun x y => by
    have := D1 x y; rw [abs_le] at this; omega
  have up : ∀ x y, D x y = 1 → ψ x y + t ≤ ⌈φ x y⌉ := fun x y h => by
    have h1 := hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h2 : ⌈ψ x y⌉ ≤ ⌈φ x y⌉ := Int.ceil_le.mpr (b x y).2
    have h3 : (⌈ψ x y⌉ : ℝ) ≤ ⌈φ x y⌉ := by exact_mod_cast h2
    simp only at h1; linarith
  have fl : ∀ x y, (⌊φ x y⌋ : ℝ) = -⌈φ y x⌉ := fun x y => by
    rw [ha x y, Int.floor_neg]; push_cast; rfl
  have b' : ∀ x y, (⌊φ x y⌋ : ℝ) ≤ ψ' x y ∧ ψ' x y ≤ ⌈φ x y⌉ := fun x y => by
    have hb := b x y
    rcases tri x y with h | h | h
    · simpa [ψ', h] using hb
    · have := up x y h
      simp only [ψ', h]; push_cast; constructor <;> linarith
    · have h' : D y x = 1 := by rw [Da, h]; rfl
      have := up y x h'
      have e1 := fl x y; have e2 := a x y
      simp only [ψ', h]; push_cast; constructor <;> linarith
  refine ih _ ?_ ψ' (fun x y => ?_) b' (fun x => ?_) rfl
  · rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      by_cases h0 : D x y = 0
      · simpa [ψ', h0] using h
      · exact Dadj x y h0
    · intro he
      have h1 : q ∈ Finset.univ.filter fun q : V × V => ¬ ∃ m : ℤ, ψ q.1 q.2 = m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Dadj _ _ (by rw [hqD]; exact one_ne_zero)⟩
      rw [← he] at h1
      refine (Finset.mem_filter.mp h1).2 ⟨⌈ψ q.1 q.2⌉, ?_⟩
      simp only [ψ', hqD, ht]; push_cast; ring
  · simp only [ψ']; rw [a x y, Da x y]; push_cast; ring
  · simp only [ψ', Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [c]
    have := Dd x
    have h2 : ∑ y, (D x y : ℝ) = 0 := by exact_mod_cast this
    rw [h2]; ring

end Integrality

end MarksUnger
