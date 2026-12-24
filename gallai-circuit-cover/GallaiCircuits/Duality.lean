/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GallaiCircuits.Decomposition
public import Mathlib.Order.Int.LeastGreatest

/-!
# A minimum weight circulation through all vertices and its integer dual

The residual graph of an optimal circulation has no negative closed walk, so distances in it are
well defined and give an integer dual solution of the same value.
-/

@[expose] public section

namespace Gallai

open Finset

variable {V : Type*}

/-- Residual steps. Each vertex `v` is split into an entry `inl v` and an exit `inr v`. -/
inductive RS (V : Type*) where
  | arc (u v : V)
  | back (u v : V)
  | thr (v : V)
  | rthr (v : V)
  deriving DecidableEq

namespace RS

def src : RS V → V ⊕ V
  | arc u _ => .inr u
  | back _ v => .inl v
  | thr v => .inl v
  | rthr v => .inr v

def tgt : RS V → V ⊕ V
  | arc _ v => .inl v
  | back u _ => .inr u
  | thr v => .inr v
  | rthr v => .inl v

def cost (w : V → V → ℤ) : RS V → ℤ
  | arc u v => w u v
  | back u v => - w u v
  | thr _ => 0
  | rthr _ => 0

end RS

/-- A nonnegative integer circulation on `Adj` through every vertex at least once. -/
structure Feas [Fintype V] (Adj : V → V → Prop) (f : V → V → ℤ) : Prop where
  nonneg : ∀ u v, 0 ≤ f u v
  supp : ∀ u v, 0 < f u v → Adj u v
  bal : ∀ p, ∑ v, f p v = ∑ u, f u p
  cover : ∀ p, 1 ≤ ∑ v, f p v

/-- The steps allowed by the circulation `f`. -/
def Valid [Fintype V] (Adj : V → V → Prop) (f : V → V → ℤ) : RS V → Prop
  | .arc u v => Adj u v
  | .back u v => 0 < f u v
  | .thr _ => True
  | .rthr v => 2 ≤ ∑ q, f v q

abbrev RWalk (x : V ⊕ V) (l : List (RS V)) (y : V ⊕ V) : Prop := IsWalk RS.src RS.tgt x l y

section Augment

variable [Fintype V] [DecidableEq V]

/-- The change on the arc `(u, v)` when the residual walk `l` is added. -/
def dl (l : List (RS V)) (u v : V) : ℤ := l.count (.arc u v) - l.count (.back u v)

omit [Fintype V] in
theorem dl_nil : dl ([] : List (RS V)) = fun _ _ => 0 := by
  funext u v; simp [dl]

omit [Fintype V] in
theorem dl_cons (s : RS V) (l : List (RS V)) (u v : V) :
    dl (s :: l) u v = dl l u v + dl [s] u v := by
  simp only [dl, List.count_cons, List.count_nil]
  push_cast
  ring

theorem dl_out (s : RS V) (p : V) : ∑ v, dl [s] p v =
    (if s.src = .inr p then 1 else 0) - (if s.tgt = .inr p then 1 else 0)
      + (if s = .thr p then 1 else 0) - (if s = .rthr p then 1 else 0) := by
  cases s <;> simp [dl, List.count_cons, RS.src, RS.tgt, ite_and]

theorem dl_in (s : RS V) (p : V) : ∑ u, dl [s] u p =
    (if s.tgt = .inl p then 1 else 0) - (if s.src = .inl p then 1 else 0)
      + (if s = .thr p then 1 else 0) - (if s = .rthr p then 1 else 0) := by
  cases s <;> simp [dl, List.count_cons, RS.src, RS.tgt, ite_and]

theorem dl_walk_out {x y : V ⊕ V} {l : List (RS V)} (h : RWalk x l y) (p : V) :
    ∑ v, dl l p v = (if x = .inr p then 1 else 0) - (if y = .inr p then 1 else 0)
      + l.count (.thr p) - l.count (.rthr p) := by
  induction l generalizing x with
  | nil => cases h; simp [dl_nil]
  | cons s l ih =>
    have h1 := ih h.2
    have h0 : s.src = x := h.1
    subst h0
    simp only [dl_cons s l, sum_add_distrib, h1, dl_out, List.count_cons, beq_iff_eq]
    push_cast
    ring

theorem dl_walk_in {x y : V ⊕ V} {l : List (RS V)} (h : RWalk x l y) (p : V) :
    ∑ u, dl l u p = (if y = .inl p then 1 else 0) - (if x = .inl p then 1 else 0)
      + l.count (.thr p) - l.count (.rthr p) := by
  induction l generalizing x with
  | nil => cases h; simp [dl_nil]
  | cons s l ih =>
    have h1 := ih h.2
    have h0 : s.src = x := h.1
    subst h0
    simp only [dl_cons s l, sum_add_distrib, h1, dl_in, List.count_cons, beq_iff_eq]
    push_cast
    ring

theorem dl_cost (w : V → V → ℤ) (l : List (RS V)) :
    ∑ u, ∑ v, dl l u v * w u v = (l.map (RS.cost w)).sum := by
  induction l with
  | nil => simp [dl_nil]
  | cons s l ih =>
    have : ∑ u, ∑ v, dl [s] u v * w u v = s.cost w := by
      cases s <;> simp [dl, List.count_cons, RS.cost, ite_and]
    simp only [dl_cons s l, add_mul, sum_add_distrib, ih, this, List.map_cons, List.sum_cons]
    ring

/-- Adding a simple closed residual walk preserves feasibility. -/
theorem Feas.augment {Adj : V → V → Prop} {f : V → V → ℤ} (hf : Feas Adj f) {x : V ⊕ V}
    {l : List (RS V)} (hl : RWalk x l x) (hd : (l.map RS.src).Nodup)
    (hv : ∀ s ∈ l, Valid Adj f s) : Feas Adj (fun u v => f u v + dl l u v) := by
  have h1 : ∀ s, l.count s ≤ 1 := List.nodup_iff_count_le_one.1 (List.Nodup.of_map _ hd)
  have hout := dl_walk_out hl
  have hin := dl_walk_in hl
  refine ⟨fun u v => ?_, fun u v h => ?_, fun p => ?_, fun p => ?_⟩
  · have h0 := hf.nonneg u v
    by_cases hm : RS.back u v ∈ l
    · have h2 : 0 < f u v := hv _ hm
      have h3 := h1 (.back u v)
      simp only [dl]; omega
    · have := List.count_eq_zero_of_not_mem hm
      simp only [dl]; omega
  · by_cases hm : RS.arc u v ∈ l
    · exact hv _ hm
    · have := List.count_eq_zero_of_not_mem hm
      apply hf.supp
      simp only [dl] at h; omega
  · simp only [sum_add_distrib, hout, hin, hf.bal p]; ring
  · have h0 := hf.cover p
    simp only [sum_add_distrib, hout]
    by_cases hm : RS.rthr p ∈ l
    · have h2 : 2 ≤ ∑ q, f p q := hv _ hm
      have h3 := h1 (.rthr p)
      omega
    · have := List.count_eq_zero_of_not_mem hm
      omega

end Augment

variable [Fintype V] [DecidableEq V]

theorem exists_feas [Nontrivial V] {Adj : V → V → Prop}
    (hD : ∀ u v, Relation.ReflTransGen Adj u v) : ∃ f, Feas Adj f := by
  have hout : ∀ u : V, ∃ v, Adj u v := fun u => by
    obtain ⟨v, hv⟩ := exists_ne u
    rcases Relation.ReflTransGen.cases_head (hD u v) with h | ⟨c, hc, -⟩
    · exact absurd h.symm hv
    · exact ⟨c, hc⟩
  choose g hg using hout
  choose C hC hgC using fun u => exists_circ_of_adj hD (hg u)
  refine ⟨fun u v => ∑ p, ((C p).count (u, v) : ℤ), fun u v => sum_nonneg fun _ _ => Int.natCast_nonneg _,
    fun u v h => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨p, -, hp⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℤ)) (by simpa using h)
    exact (hC p).adj (u, v) (List.count_pos_iff.1 (by exact_mod_cast hp))
  · rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun u i => ((C i).count (u, p) : ℤ))]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨x, hx⟩ := (hC i).closed
    exact closed_balance hx p
  · have h1 : (1 : ℤ) ≤ (C p).count (p, g p) := by exact_mod_cast List.count_pos_iff.2 (hgC p)
    have h2 : ((C p).count (p, g p) : ℤ) ≤ ∑ i, ((C i).count (p, g p) : ℤ) :=
      single_le_sum (f := fun i => ((C i).count (p, g p) : ℤ)) (fun i _ => by positivity)
        (mem_univ p)
    have h3 : ∑ i, ((C i).count (p, g p) : ℤ) ≤ ∑ v, ∑ i, ((C i).count (p, v) : ℤ) :=
      single_le_sum (f := fun v => ∑ i, ((C i).count (p, v) : ℤ))
        (fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _)
        (mem_univ (g p))
    linarith

omit [DecidableEq V] in
/-- The residual graph is strongly connected. -/
theorem exists_rwalk [Nontrivial V] {Adj : V → V → Prop}
    (hD : ∀ u v, Relation.ReflTransGen Adj u v) (f : V → V → ℤ) (x y : V ⊕ V) :
    ∃ l, RWalk x l y ∧ ∀ s ∈ l, Valid Adj f s := by
  have trans : ∀ {x y z : V ⊕ V}, (∃ l, RWalk x l y ∧ ∀ s ∈ l, Valid Adj f s) →
      (∃ l, RWalk y l z ∧ ∀ s ∈ l, Valid Adj f s) → ∃ l, RWalk x l z ∧ ∀ s ∈ l, Valid Adj f s := by
    rintro x y z ⟨l, h1, h2⟩ ⟨m, h3, h4⟩
    exact ⟨l ++ m, isWalk_append.2 ⟨y, h1, h3⟩, fun s hs =>
      (List.mem_append.1 hs).elim (h2 s) (h4 s)⟩
  have thr : ∀ v, ∃ l, RWalk (.inl v) l (.inr v) ∧ ∀ s ∈ l, Valid Adj f s := fun v =>
    ⟨[.thr v], ⟨rfl, rfl⟩, by simp [Valid]⟩
  have arc : ∀ u v, Adj u v → ∃ l, RWalk (.inr u) l (.inl v) ∧ ∀ s ∈ l, Valid Adj f s :=
    fun u v h => ⟨[.arc u v], ⟨rfl, rfl⟩, by simpa [Valid] using h⟩
  have inin : ∀ u v, ∃ l, RWalk (.inl u) l (.inl v) ∧ ∀ s ∈ l, Valid Adj f s := fun u v => by
    induction hD u v with
    | refl => exact ⟨[], rfl, by simp⟩
    | tail _ h ih => exact trans ih (trans (thr _) (arc _ _ h))
  have toIn : ∀ x v, ∃ l, RWalk x l (.inl v) ∧ ∀ s ∈ l, Valid Adj f s := fun x v => by
    rcases x with u | u
    · exact inin u v
    · obtain ⟨q, hq⟩ := exists_ne u
      rcases Relation.ReflTransGen.cases_head (hD u q) with h | ⟨c, hc, -⟩
      · exact absurd h.symm hq
      · exact trans (arc _ _ hc) (inin c v)
  rcases y with v | v
  · exact toIn x v
  · exact trans (toIn x v) (thr v)

/-- Duality: a circulation `f` and an integer weighting `y` of the vertices with the same value,
such that `y` is bounded by `w` on every circuit. -/
theorem exists_dual [Nontrivial V] {Adj : V → V → Prop}
    (hD : ∀ u v, Relation.ReflTransGen Adj u v) {w : V → V → ℤ}
    (hw : ∀ l, IsCirc Adj l → 1 ≤ wt w l) :
    ∃ f, Feas Adj f ∧ ∃ y : V → ℤ, (∀ v, 0 ≤ y v) ∧
      (∑ u, ∑ v, f u v * w u v = ∑ v, y v) ∧
      ∀ l, IsCirc Adj l → ((l.map Prod.fst).map y).sum ≤ wt w l := by
  let c : (V → V → ℤ) → ℤ := fun f => ∑ u, ∑ v, f u v * w u v
  have hc0 : ∀ f, Feas Adj f → 0 ≤ c f := fun f hf => by
    obtain ⟨M, -, h, -⟩ := decomp hw f hf.nonneg hf.supp hf.bal
    exact le_trans (by positivity) h
  obtain ⟨f, hf, hmin⟩ := WellFounded.has_min (measure fun f => (c f).toNat).wf
    {f | Feas Adj f} (exists_feas hD)
  have hf : Feas Adj f := hf
  -- there are no negative closed residual walks
  have hneg : ∀ x l, RWalk x l x → (∀ s ∈ l, Valid Adj f s) → 0 ≤ (l.map (RS.cost w)).sum := by
    intro x l hl hv
    by_contra hlt
    obtain ⟨p, m, h1, h2, h3, h4⟩ := exists_simple_neg (RS.cost w) hl (not_le.1 hlt)
    have hf' := hf.augment h1 h2 fun s hs => hv s (h4 s hs)
    have hc' : c (fun u v => f u v + dl m u v) = c f + (m.map (RS.cost w)).sum := by
      simp only [c, add_mul, sum_add_distrib, dl_cost]
    have h5 := hc0 _ hf'
    have h6 := hc0 _ hf
    exact hmin _ hf' (show (c fun u v => f u v + dl m u v).toNat < (c f).toNat by omega)
  -- shortest distances from a root
  obtain ⟨r⟩ : Nonempty (V ⊕ V) := inferInstance
  have hdist : ∀ x, ∃ d : ℤ, (∃ l, RWalk r l x ∧ (∀ s ∈ l, Valid Adj f s) ∧
      (l.map (RS.cost w)).sum = d) ∧ ∀ l, RWalk r l x → (∀ s ∈ l, Valid Adj f s) →
        d ≤ (l.map (RS.cost w)).sum := by
    intro x
    obtain ⟨b, hb1, hb2⟩ := exists_rwalk hD f x r
    obtain ⟨a, ha1, ha2⟩ := exists_rwalk hD f r x
    obtain ⟨d, hd, hle⟩ := Int.exists_least_of_bdd
      (P := fun d => ∃ l, RWalk r l x ∧ (∀ s ∈ l, Valid Adj f s) ∧ (l.map (RS.cost w)).sum = d)
      ⟨-(b.map (RS.cost w)).sum, by
        rintro z ⟨l, h1, h2, rfl⟩
        have := hneg r (l ++ b) (isWalk_append.2 ⟨x, h1, hb1⟩) fun s hs =>
          (List.mem_append.1 hs).elim (h2 s) (hb2 s)
        simp only [List.map_append, List.sum_append] at this
        linarith⟩ ⟨_, a, ha1, ha2, rfl⟩
    exact ⟨d, hd, fun l h1 h2 => hle _ ⟨l, h1, h2, rfl⟩⟩
  choose d hd hle using hdist
  have hstep : ∀ s, Valid Adj f s → d s.tgt ≤ d s.src + s.cost w := by
    intro s hs
    obtain ⟨l, h1, h2, h3⟩ := hd s.src
    have := hle s.tgt (l ++ [s]) (isWalk_append.2 ⟨_, h1, rfl, rfl⟩) (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact h2 t ht
      · rw [List.mem_singleton.1 ht]; exact hs)
    simpa [h3] using this
  have harc : ∀ u v, Adj u v → d (.inl v) ≤ d (.inr u) + w u v := fun u v h =>
    hstep (.arc u v) h
  have hback : ∀ u v, 0 < f u v → d (.inr u) ≤ d (.inl v) + - w u v := fun u v h =>
    hstep (.back u v) h
  have hthr : ∀ v, d (.inr v) ≤ d (.inl v) + 0 := fun v => hstep (.thr v) trivial
  have hrthr : ∀ v, 2 ≤ ∑ q, f v q → d (.inl v) ≤ d (.inr v) + 0 := fun v h =>
    hstep (.rthr v) h
  refine ⟨f, hf, fun v => d (.inl v) - d (.inr v), fun v => by linarith [hthr v], ?_, ?_⟩
  · have h1 : ∀ u v, f u v * w u v = f u v * d (.inl v) - f u v * d (.inr u) := fun u v => by
      rcases (hf.nonneg u v).eq_or_lt with h | h
      · simp [← h]
      · have : w u v = d (.inl v) - d (.inr u) := by
          linarith [harc u v (hf.supp u v h), hback u v h]
        rw [this]; ring
    have h2 : ∑ u, ∑ v, f u v * d (.inl v) = ∑ v, (∑ q, f v q) * d (.inl v) := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [hf.bal v, sum_mul]
    simp only [h1, sum_sub_distrib, h2]
    simp only [← sum_mul, ← sum_sub_distrib, ← mul_sub]
    refine sum_congr rfl fun v _ => ?_
    rcases (hf.cover v).eq_or_lt with h | h
    · rw [← h, one_mul]
    · have : d (.inl v) - d (.inr v) = 0 := by linarith [hthr v, hrthr v (by omega)]
      rw [this, mul_zero]
  · intro l hl
    have key : ∀ (l : List (V × V)) (x y : V), Walk x l y → (∀ s ∈ l, Adj s.1 s.2) →
        ((l.map Prod.fst).map fun v => d (.inl v) - d (.inr v)).sum + d (.inl y)
          ≤ wt w l + d (.inl x) := by
      intro l
      induction l with
      | nil => intro x y h _; cases h; simp [wt]
      | cons s l ih =>
        intro x y h ha
        have h1 := ih _ _ h.2 fun t ht => ha t (List.mem_cons_of_mem _ ht)
        have h2 := harc _ _ (ha s List.mem_cons_self)
        have h0 : s.1 = x := h.1
        subst h0
        simp only [wt, List.map_cons, List.sum_cons] at h1 ⊢
        linarith
    obtain ⟨x, hx⟩ := hl.closed
    linarith [key l x x hx hl.adj]

end Gallai
