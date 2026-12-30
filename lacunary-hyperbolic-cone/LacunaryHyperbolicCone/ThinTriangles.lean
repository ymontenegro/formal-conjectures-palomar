/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.ThinTrianglesStatement

@[expose] public section

/-!
# Thin triangles

The proof is by induction on polygons with three geodesic sides and at most one arc of a cell at
each corner. The cut uses the contacts with the Greendlinger cell that are closest to the
distinguished edge.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry

section Lists
variable {G S : Type} [Group G] (s : S → G)

theorem mem_edges_split {e : G × S} {x : G} {w} (h : e ∈ edges s x w) :
    ∃ u a t, w = u ++ a :: t ∧ edgeOf s (x * ev s u) a = e := by
  obtain ⟨u, a, t, h1, h2, -⟩ := last_split s (· = e) x w ⟨e, h, rfl⟩
  exact ⟨u, a, t, h1, h2⟩

/-- A geodesic does not repeat edges. -/
theorem Geo.nodup {w} (h : Geo s w) (x : G) : (edges s x w).Nodup := by
  induction w generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [edges_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih (Geo.right (u := [a]) s h) _⟩
    obtain ⟨u, b, r, rfl, he⟩ := mem_edges_split s hm
    have hne : ∀ w₁ w₂, a :: (u ++ b :: r) = w₁ ++ w₂ → w₁ ≠ [] → ev s w₁ ≠ 1 := by
      intro w₁ w₂ hw h1 h2
      rw [hw] at h
      have := (Geo.left s h) [] (by rw [h2]; rfl)
      exact h1 (List.length_eq_zero_iff.mp (Nat.le_zero.mp this))
    rcases edgeOf_eq s he with ⟨h1, -⟩ | ⟨-, h1⟩
    · refine hne (a :: u) (b :: r) rfl (by simp) ?_
      rw [ev_cons]; rw [mul_assoc] at h1; simpa using h1
    · refine hne (a :: (u ++ [b])) r (by simp) (by simp) ?_
      simp only [ev_cons, ev_append, ev_nil, mul_one]
      rw [mul_assoc, mul_assoc] at h1; simpa using h1

/-- `y` is a vertex of the walk `w` that starts at `x`. -/
def On (x : G) (w : List (S × Bool)) (y : G) : Prop := ∃ u v, w = u ++ v ∧ y = x * ev s u

variable {s}
theorem On.left {x : G} {u w y} (h : On s x u y) : On s x (u ++ w) y := by
  obtain ⟨p, q, rfl, rfl⟩ := h; exact ⟨p, q ++ w, by simp, rfl⟩
theorem On.right {x : G} {u w y} (h : On s (x * ev s u) w y) : On s x (u ++ w) y := by
  obtain ⟨p, q, rfl, rfl⟩ := h; exact ⟨u ++ p, q, by simp, by simp [mul_assoc]⟩
theorem On.tail {x : G} {u a t y} (h : On s (x * ev s u * lv s a) t y) :
    On s x (u ++ a :: t) y := by
  have : On s x ((u ++ [a]) ++ t) y := On.right (by simpa [mul_assoc] using h)
  simpa using this
theorem On.nil {x y : G} (h : On s x [] y) : y = x := by
  obtain ⟨p, q, h1, rfl⟩ := h
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h1.symm
  simp
theorem On.mid (x : G) (u w) : On s x (u ++ w) (x * ev s u) := ⟨u, w, rfl, rfl⟩
theorem On.mid' (x : G) (u a t) : On s x (u ++ a :: t) (x * ev s u * lv s a) :=
  ⟨u ++ [a], t, by simp, by simp [mul_assoc]⟩
end Lists

namespace CellSystem
variable {G S : Type} [Group G] {s : S → G} (K : CellSystem s)

/-- The walk avoids the edges of the cell. -/
def Av (b : K.I) (x : G) (w : List (S × Bool)) : Prop := ∀ k, K.ce b k ∉ edges s x w
def Vx (b : K.I) (y : G) : Prop := ∃ k, K.v b k = y

variable {K}
theorem Av.left {b x u w} (h : K.Av b x (u ++ w)) : K.Av b x u := fun k hk ↦
  h k (by rw [edges_append]; exact List.mem_append_left _ hk)
theorem Av.right {b x u w} (h : K.Av b x (u ++ w)) : K.Av b (x * ev s u) w := fun k hk ↦
  h k (by rw [edges_append]; exact List.mem_append_right _ hk)
theorem Av.tail {b x u a t} (h : K.Av b x (u ++ a :: t)) :
    K.Av b (x * ev s u * lv s a) t := fun k hk ↦
  h.right k (by rw [edges_cons]; exact List.mem_cons_of_mem _ hk)
theorem Av.nil {b x} : K.Av b x [] := fun k hk ↦ by simp at hk
variable (K)

theorem firstcut {f : K.I} {x : G} {w} (h : ¬ K.Av f x w) :
    ∃ u a t, w = u ++ a :: t ∧ K.Av f x u ∧ K.Vx f (x * ev s u) ∧
      K.Vx f (x * ev s u * lv s a) := by
  unfold Av at h; push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, a, t, h1, ⟨j, hj⟩, h3⟩ :=
    first_split s (fun e ↦ ∃ k, K.ce f k = e) x w ⟨_, hk, k, rfl⟩
  exact ⟨u, a, t, h1, fun k hk ↦ h3 _ hk ⟨k, rfl⟩, (K.mem_ends hj.symm).1, (K.mem_ends hj.symm).2⟩

theorem lastcut {f : K.I} {x : G} {w} (h : ¬ K.Av f x w) :
    ∃ u a t, w = u ++ a :: t ∧ K.Av f (x * ev s u * lv s a) t ∧ K.Vx f (x * ev s u) ∧
      K.Vx f (x * ev s u * lv s a) := by
  unfold Av at h; push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, a, t, h1, ⟨j, hj⟩, h3⟩ :=
    last_split s (fun e ↦ ∃ k, K.ce f k = e) x w ⟨_, hk, k, rfl⟩
  exact ⟨u, a, t, h1, fun k hk ↦ h3 _ hk ⟨k, rfl⟩, (K.mem_ends hj.symm).1, (K.mem_ends hj.symm).2⟩

theorem vx_dist {f : K.I} {x y : G} (hx : K.Vx f x) (hy : K.Vx f y) :
    2 * len s (x⁻¹ * y) ≤ K.ρ f := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [K.dist]
  have := ZMod.natAbs_valMinAbs_le (j - i)
  omega

/-- Corner: a point, or two vertices of a cell. -/
def Cor (o : Option K.I) (y y' : G) : Prop :=
  (o = none ∧ y = y') ∨ ∃ b, o = some b ∧ K.Vx b y ∧ K.Vx b y'

theorem cor_arc {o : Option K.I} {y y' : G} (h : K.Cor o y y') : ∃ A, y * ev s A = y' ∧
    (∀ f, o ≠ some f → 24 * K.cnt f (edges s y A) ≤ 2 * K.ρ f + 24) ∧
    (∀ f, 2 * K.cnt f (edges s y A) ≤ K.ρ f ∨ o ≠ some f) ∧
    (∀ e ∈ edges s y A, ∃ b, o = some b ∧ ∃ k, K.ce b k = e) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, rfl, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · refine ⟨[], by simp, fun f _ ↦ ?_, fun f ↦ .inr (by simp), by simp⟩
    rw [K.cnt_zero f _ (by simp)]; omega
  · obtain ⟨A, h1, h2, -, h3⟩ := K.arc b i j
    refine ⟨A, h1, fun f hf ↦ K.cnt_inter (fun h ↦ hf (congrArg some h.symm)) _ h3, fun f ↦ ?_,
      fun e he ↦ ⟨b, rfl, h3 e he⟩⟩
    by_cases hf : f = b
    · subst hf
      have := K.cnt_le_length f (edges s (K.v f i) A)
      rw [edges_length] at this
      exact .inl (by omega)
    · exact .inr (fun h ↦ hf (Option.some.inj h).symm)

/-- Polygon of the induction. -/
structure St (x₀ : G) (γ : List (S × Bool)) (y₁ : G) (s₂ : List (S × Bool)) (y₃ : G)
    (s₃ : List (S × Bool)) (o₁ o₂ o₃ : Option K.I) : Prop where
  g₁ : Geo s γ
  g₂ : Geo s s₂
  g₃ : Geo s s₃
  c₁ : K.Cor o₁ (x₀ * ev s γ) y₁
  c₂ : K.Cor o₂ (y₁ * ev s s₂) y₃
  c₃ : K.Cor o₃ (y₃ * ev s s₃) x₀
  a₁ : ∀ b, o₁ = some b → K.Av b x₀ γ ∧ K.Av b y₁ s₂ ∧ K.Av b y₃ s₃
  a₂ : ∀ b, o₂ = some b → K.Av b x₀ γ ∧ K.Av b y₁ s₂ ∧ K.Av b y₃ s₃
  a₃ : ∀ b, o₃ = some b → K.Av b x₀ γ ∧ K.Av b y₁ s₂ ∧ K.Av b y₃ s₃
  d₁₂ : ∀ b, o₁ = some b → o₂ ≠ some b
  d₁₃ : ∀ b, o₁ = some b → o₃ ≠ some b
  d₂₃ : ∀ b, o₂ = some b → o₃ ≠ some b

/-- What Greendlinger's lemma gives for a polygon: the distinguished edge is in another side, or
there is a bounded cell, different from the corners, that touches at least two sides. -/
theorem St.green (hbig : ∀ c, 37 ≤ K.ρ c) {x₀ γ y₁ s₂ y₃ s₃ o₁ o₂ o₃}
    (h : K.St x₀ γ y₁ s₂ y₃ s₃ o₁ o₂ o₃) :
    (∀ e ∈ edges s x₀ γ, e ∈ edges s y₁ s₂ ∨ e ∈ edges s y₃ s₃) ∨
    ∃ f, 14 * K.ρ f ≤ 24 * (γ.length + s₂.length + s₃.length) + 72 ∧
      o₁ ≠ some f ∧ o₂ ≠ some f ∧ o₃ ≠ some f ∧
      (K.Av f x₀ γ → ¬ K.Av f y₁ s₂ ∧ ¬ K.Av f y₃ s₃) ∧
      (K.Av f y₁ s₂ → ¬ K.Av f y₃ s₃) := by
  obtain ⟨A₁, e₁, p₁, q₁, r₁⟩ := K.cor_arc h.c₁
  obtain ⟨A₂, e₂, p₂, q₂, r₂⟩ := K.cor_arc h.c₂
  obtain ⟨A₃, e₃, p₃, q₃, r₃⟩ := K.cor_arc h.c₃
  let W := γ ++ (A₁ ++ (s₂ ++ (A₂ ++ (s₃ ++ A₃))))
  have hWe : edges s x₀ W = edges s x₀ γ ++ (edges s (x₀ * ev s γ) A₁ ++ (edges s y₁ s₂ ++
      (edges s (y₁ * ev s s₂) A₂ ++ (edges s y₃ s₃ ++ edges s (y₃ * ev s s₃) A₃)))) := by
    simp only [W, edges_append, e₁, e₂]
  have hW1 : ev s W = 1 := by
    have : x₀ * ev s W = x₀ := by
      simp only [W, ev_append, ← mul_assoc, e₁, e₂, e₃]
    simpa using this
  by_cases hfree : FreeGroup.mk W = 1
  · left
    intro e he
    by_contra hno
    push Not at hno
    have hz : net s e x₀ W = 0 := by
      have := net_mk s e x₀ (u := W) (w := []) (by rw [hfree]; rfl)
      simpa [net] using this
    have z₁ := net_of_notMem s (w := A₁) (x := x₀ * ev s γ) (e := e) fun hm ↦ by
      obtain ⟨b, hb, k, rfl⟩ := r₁ e hm; exact (h.a₁ b hb).1 k he
    have z₂ := net_of_notMem s (w := A₂) (x := y₁ * ev s s₂) (e := e) fun hm ↦ by
      obtain ⟨b, hb, k, rfl⟩ := r₂ e hm; exact (h.a₂ b hb).1 k he
    have z₃ := net_of_notMem s (w := A₃) (x := y₃ * ev s s₃) (e := e) fun hm ↦ by
      obtain ⟨b, hb, k, rfl⟩ := r₃ e hm; exact (h.a₃ b hb).1 k he
    simp only [W, net_append, e₁, e₂, z₁, z₂, z₃, net_of_notMem s hno.1,
      net_of_notMem s hno.2, add_zero] at hz
    exact net_of_nodup s (h.g₁.nodup s x₀) he hz
  · right
    obtain ⟨f, hf⟩ := K.green x₀ W hW1 hfree
    change 20 * K.ρ f ≤ 24 * K.cnt f (edges s x₀ W) at hf
    rw [hWe] at hf
    have hb := hbig f
    have c1 := K.cnt_append f (edges s x₀ γ) (edges s (x₀ * ev s γ) A₁ ++ (edges s y₁ s₂ ++
      (edges s (y₁ * ev s s₂) A₂ ++ (edges s y₃ s₃ ++ edges s (y₃ * ev s s₃) A₃))))
    have c2 := K.cnt_append f (edges s (x₀ * ev s γ) A₁) (edges s y₁ s₂ ++
      (edges s (y₁ * ev s s₂) A₂ ++ (edges s y₃ s₃ ++ edges s (y₃ * ev s s₃) A₃)))
    have c3 := K.cnt_append f (edges s y₁ s₂)
      (edges s (y₁ * ev s s₂) A₂ ++ (edges s y₃ s₃ ++ edges s (y₃ * ev s s₃) A₃))
    have c4 := K.cnt_append f (edges s (y₁ * ev s s₂) A₂)
      (edges s y₃ s₃ ++ edges s (y₃ * ev s s₃) A₃)
    have c5 := K.cnt_append f (edges s y₃ s₃) (edges s (y₃ * ev s s₃) A₃)
    have g1 := K.cnt_geo f x₀ γ h.g₁
    have g2 := K.cnt_geo f y₁ s₂ h.g₂
    have g3 := K.cnt_geo f y₃ s₃ h.g₃
    have l1 := K.cnt_le_length f (edges s x₀ γ)
    have l2 := K.cnt_le_length f (edges s y₁ s₂)
    have l3 := K.cnt_le_length f (edges s y₃ s₃)
    rw [edges_length] at l1 l2 l3
    have n1 : o₁ ≠ some f := fun ho ↦ by
      obtain ⟨u1, u2, u3⟩ := h.a₁ f ho
      have := K.cnt_zero f _ u1; have := K.cnt_zero f _ u2; have := K.cnt_zero f _ u3
      have := (q₁ f).resolve_right (not_not.mpr ho)
      have := p₂ f (h.d₁₂ f ho); have := p₃ f (h.d₁₃ f ho)
      omega
    have n2 : o₂ ≠ some f := fun ho ↦ by
      obtain ⟨u1, u2, u3⟩ := h.a₂ f ho
      have := K.cnt_zero f _ u1; have := K.cnt_zero f _ u2; have := K.cnt_zero f _ u3
      have := (q₂ f).resolve_right (not_not.mpr ho)
      have := p₁ f n1; have := p₃ f (h.d₂₃ f ho)
      omega
    have n3 : o₃ ≠ some f := fun ho ↦ by
      obtain ⟨u1, u2, u3⟩ := h.a₃ f ho
      have := K.cnt_zero f _ u1; have := K.cnt_zero f _ u2; have := K.cnt_zero f _ u3
      have := (q₃ f).resolve_right (not_not.mpr ho)
      have := p₁ f n1; have := p₂ f n2
      omega
    have t1 := p₁ f n1
    have t2 := p₂ f n2
    have t3 := p₃ f n3
    refine ⟨f, by omega, n1, n2, n3, fun v1 ↦ ⟨fun v2 ↦ ?_, fun v3 ↦ ?_⟩, fun v2 v3 ↦ ?_⟩
    · have := K.cnt_zero f _ v1; have := K.cnt_zero f _ v2; omega
    · have := K.cnt_zero f _ v1; have := K.cnt_zero f _ v3; omega
    · have := K.cnt_zero f _ v2; have := K.cnt_zero f _ v3; omega

/-- `g` is close to another side, with a cell whose size is controlled by `N`. -/
def Near (N : ℕ) (g y₁ : G) (s₂ : List (S × Bool)) (y₃ : G) (s₃ : List (S × Bool)) : Prop :=
  ∃ y, (On s y₁ s₂ y ∨ On s y₃ s₃ y) ∧
    (g = y ∨ ∃ f, 14 * K.ρ f ≤ 24 * N + 72 ∧ len s (g⁻¹ * y) ≤ K.ρ f)

theorem Near.mono {N g y₁ s₂ y₃ s₃ y₁' s₂' y₃' s₃'} (h : K.Near N g y₁ s₂ y₃ s₃)
    (hs : ∀ y, On s y₁ s₂ y ∨ On s y₃ s₃ y → On s y₁' s₂' y ∨ On s y₃' s₃' y) :
    K.Near N g y₁' s₂' y₃' s₃' := by
  obtain ⟨y, h1, h2⟩ := h; exact ⟨y, hs y h1, h2⟩

theorem thin (hbig : ∀ c, 37 ≤ K.ρ c) (N : ℕ) : ∀ (n : ℕ) (x₀ : G) (p) (a) (q) (y₁ : G) (s₂)
    (y₃ : G) (s₃) (o₁ o₂ o₃), (p ++ a :: q).length + s₂.length + s₃.length ≤ n → n ≤ N →
    K.St x₀ (p ++ a :: q) y₁ s₂ y₃ s₃ o₁ o₂ o₃ →
    ∀ g, (g = x₀ * ev s p ∨ g = x₀ * ev s p * lv s a) → K.Near N g y₁ s₂ y₃ s₃ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x₀ p a q y₁ s₂ y₃ s₃ o₁ o₂ o₃ hn hN h g hg
  rcases h.green K hbig with hall | ⟨f, hsz, n1, n2, n3, t1, t2⟩
  · -- the distinguished edge appears again in another side
    have he := hall (edgeOf s (x₀ * ev s p) a) (by simp [edges_append])
    have aux : ∀ y w, edgeOf s (x₀ * ev s p) a ∈ edges s y w → On s y w g := by
      intro y w hm
      obtain ⟨u, b, t, rfl, hb⟩ := mem_edges_split s hm
      rcases edgeOf_eq s hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hg with rfl | rfl
      · rw [← h1]; exact On.mid _ _ _
      · rw [← h2]; exact On.mid' _ _ _ _
      · rw [← h2]; exact On.mid' _ _ _ _
      · rw [← h1]; exact On.mid _ _ _
    exact ⟨g, he.imp (aux _ _) (aux _ _), .inl rfl⟩
  have hsz' : 14 * K.ρ f ≤ 24 * N + 72 := by omega
  have eγ : p ++ a :: q = (p ++ [a]) ++ q := by simp
  have ha : ∀ {b}, K.Av b x₀ (p ++ [a]) → K.Av b (x₀ * ev s p) (a :: q) →
      K.Av b x₀ (p ++ a :: q) := by
    intro b h1 h2 k hk
    rw [edges_append, List.mem_append] at hk
    exact hk.elim (h1.left k) (h2 k)
  by_cases hL : K.Av f x₀ (p ++ [a]) <;> by_cases hR : K.Av f (x₀ * ev s p) (a :: q)
  · -- no contact in the distinguished side
    obtain ⟨m2, m3⟩ := t1 (ha hL hR)
    obtain ⟨u, b, t, rfl, k1, k2, -⟩ := K.firstcut m2
    obtain ⟨u', b', t', rfl, k1', -, k3'⟩ := K.lastcut m3
    have hst : K.St x₀ (p ++ a :: q) y₁ u (y₃ * ev s u' * lv s b') t' o₁ (some f) o₃ :=
      { g₁ := h.g₁
        g₂ := h.g₂.left
        g₃ := (Geo.right (u := [b']) s h.g₃.right)
        c₁ := h.c₁
        c₂ := .inr ⟨f, rfl, k2, k3'⟩
        c₃ := by have := h.c₃; simpa [mul_assoc] using this
        a₁ := fun b hb ↦ ⟨(h.a₁ b hb).1, (h.a₁ b hb).2.1.left, (h.a₁ b hb).2.2.tail⟩
        a₂ := fun b hb ↦ by cases hb; exact ⟨ha hL hR, k1, k1'⟩
        a₃ := fun b hb ↦ ⟨(h.a₃ b hb).1, (h.a₃ b hb).2.1.left, (h.a₃ b hb).2.2.tail⟩
        d₁₂ := fun b hb hb' ↦ n1 (hb.trans hb'.symm ▸ rfl)
        d₁₃ := h.d₁₃
        d₂₃ := fun b hb ↦ by cases hb; exact n3 }
    refine (ih _ ?_ x₀ p a q _ _ _ _ _ _ _ le_rfl ?_ hst g hg).mono K fun y hy ↦
      hy.imp On.left On.tail
    · simp only [List.length_append, List.length_cons] at hn ⊢; omega
    · simp only [List.length_append, List.length_cons] at hn ⊢; omega
  · -- contact only after the edge
    have hR' : ¬ K.Av f (x₀ * ev s p * lv s a) q := by
      intro hq
      apply hR
      intro k hk
      rw [edges_cons, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact hL k (by simp [edges_append, hk])
      · exact hq k hk
    obtain ⟨q₁, b, q₂, rfl, k1, k2, -⟩ := K.firstcut hR'
    have hav : K.Av f x₀ (p ++ a :: q₁) := by
      intro k hk
      rw [show p ++ a :: q₁ = (p ++ [a]) ++ q₁ by simp, edges_append, List.mem_append] at hk
      refine hk.elim (hL k) fun hk ↦ k1 k ?_
      simpa [mul_assoc] using hk
    have eq : p ++ a :: (q₁ ++ b :: q₂) = (p ++ a :: q₁) ++ b :: q₂ := by simp
    have hend : K.Vx f (x₀ * ev s (p ++ a :: q₁)) := by simpa [mul_assoc] using k2
    have G1 : Geo s (p ++ a :: q₁) := by have := h.g₁; rw [eq] at this; exact this.left
    have sub : ∀ {b'}, K.Av b' x₀ (p ++ a :: (q₁ ++ b :: q₂)) → K.Av b' x₀ (p ++ a :: q₁) := by
      intro b' hb'; rw [eq] at hb'; exact hb'.left
    by_cases h3 : K.Av f y₃ s₃
    · have h2 : ¬ K.Av f y₁ s₂ := fun h2 ↦ t2 h2 h3
      obtain ⟨u, c, t, rfl, j1, -, j3⟩ := K.lastcut h2
      have hst : K.St x₀ (p ++ a :: q₁) (y₁ * ev s u * lv s c) t y₃ s₃ (some f) o₂ o₃ :=
        { g₁ := G1
          g₂ := (Geo.right (u := [c]) s h.g₂.right)
          g₃ := h.g₃
          c₁ := .inr ⟨f, rfl, hend, j3⟩
          c₂ := by have := h.c₂; simpa [mul_assoc] using this
          c₃ := h.c₃
          a₁ := fun b hb ↦ by cases hb; exact ⟨hav, j1, h3⟩
          a₂ := fun b hb ↦ ⟨sub (h.a₂ b hb).1, (h.a₂ b hb).2.1.tail, (h.a₂ b hb).2.2⟩
          a₃ := fun b hb ↦ ⟨sub (h.a₃ b hb).1, (h.a₃ b hb).2.1.tail, (h.a₃ b hb).2.2⟩
          d₁₂ := fun b hb ↦ by cases hb; exact n2
          d₁₃ := fun b hb ↦ by cases hb; exact n3
          d₂₃ := h.d₂₃ }
      refine (ih _ ?_ x₀ p a q₁ _ _ _ _ _ _ _ le_rfl ?_ hst g hg).mono K fun y hy ↦
        hy.imp On.tail id
      · simp only [List.length_append, List.length_cons] at hn ⊢; omega
      · simp only [List.length_append, List.length_cons] at hn ⊢; omega
    · obtain ⟨u, c, t, rfl, j1, -, j3⟩ := K.lastcut h3
      have hst : K.St x₀ (p ++ a :: q₁) (y₃ * ev s u * lv s c) [] (y₃ * ev s u * lv s c) t
          (some f) none o₃ :=
        { g₁ := G1
          g₂ := fun _ _ ↦ Nat.zero_le _
          g₃ := (Geo.right (u := [c]) s h.g₃.right)
          c₁ := .inr ⟨f, rfl, hend, j3⟩
          c₂ := .inl ⟨rfl, by simp⟩
          c₃ := by have := h.c₃; simpa [mul_assoc] using this
          a₁ := fun b hb ↦ by cases hb; exact ⟨hav, Av.nil, j1⟩
          a₂ := fun b hb ↦ by cases hb
          a₃ := fun b hb ↦ ⟨sub (h.a₃ b hb).1, Av.nil, (h.a₃ b hb).2.2.tail⟩
          d₁₂ := fun b hb hb' ↦ by cases hb'
          d₁₃ := fun b hb ↦ by cases hb; exact n3
          d₂₃ := fun b hb ↦ by cases hb }
      refine (ih _ ?_ x₀ p a q₁ _ _ _ _ _ _ _ le_rfl ?_ hst g hg).mono K fun y hy ↦ .inr ?_
      · simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega
      · simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega
      · rcases hy with hy | hy
        · rw [hy.nil]; exact On.mid' _ _ _ _
        · exact hy.tail
  · -- contact only before the edge
    have hL' : ¬ K.Av f x₀ p := by
      intro hq
      apply hL
      intro k hk
      rw [edges_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact hq k hk
      · exact hR k (by simp only [edges_cons, edges_nil, List.mem_singleton] at hk; simp [hk])
    obtain ⟨p₁, b, p₂, rfl, k1, -, k3⟩ := K.lastcut hL'
    set x₀' := x₀ * ev s p₁ * lv s b with hx₀'
    have ep : x₀ * ev s (p₁ ++ b :: p₂) = x₀' * ev s p₂ := by simp [hx₀', mul_assoc]
    have eq : (p₁ ++ b :: p₂) ++ a :: q = p₁ ++ b :: (p₂ ++ a :: q) := by simp
    have hav : K.Av f x₀' (p₂ ++ a :: q) := by
      intro k hk
      rw [edges_append, List.mem_append] at hk
      refine hk.elim (k1 k) fun hk ↦ hR k ?_
      rw [ep]; exact hk
    have G1 : Geo s (p₂ ++ a :: q) := by
      have := h.g₁; rw [eq] at this; exact Geo.right (u := [b]) s this.right
    have sub : ∀ {b'}, K.Av b' x₀ ((p₁ ++ b :: p₂) ++ a :: q) → K.Av b' x₀' (p₂ ++ a :: q) := by
      intro b' hb'; rw [eq] at hb'; exact hb'.tail
    have C1 : K.Cor o₁ (x₀' * ev s (p₂ ++ a :: q)) y₁ := by
      have := h.c₁; simpa [hx₀', mul_assoc] using this
    rw [ep] at hg
    by_cases h2 : K.Av f y₁ s₂
    · have h3 := t2 h2
      obtain ⟨u, c, t, rfl, j1, j2, -⟩ := K.firstcut h3
      have hst : K.St x₀' (p₂ ++ a :: q) y₁ s₂ y₃ u o₁ o₂ (some f) :=
        { g₁ := G1
          g₂ := h.g₂
          g₃ := h.g₃.left
          c₁ := C1
          c₂ := h.c₂
          c₃ := .inr ⟨f, rfl, j2, k3⟩
          a₁ := fun b hb ↦ ⟨sub (h.a₁ b hb).1, (h.a₁ b hb).2.1, (h.a₁ b hb).2.2.left⟩
          a₂ := fun b hb ↦ ⟨sub (h.a₂ b hb).1, (h.a₂ b hb).2.1, (h.a₂ b hb).2.2.left⟩
          a₃ := fun b hb ↦ by cases hb; exact ⟨hav, h2, j1⟩
          d₁₂ := h.d₁₂
          d₁₃ := fun b hb hb' ↦ by cases hb'; exact n1 hb
          d₂₃ := fun b hb hb' ↦ by cases hb'; exact n2 hb }
      refine (ih _ ?_ x₀' p₂ a q _ _ _ _ _ _ _ le_rfl ?_ hst g hg).mono K fun y hy ↦
        hy.imp id On.left
      · simp only [List.length_append, List.length_cons] at hn ⊢; omega
      · simp only [List.length_append, List.length_cons] at hn ⊢; omega
    · obtain ⟨u, c, t, rfl, j1, j2, -⟩ := K.firstcut h2
      have hst : K.St x₀' (p₂ ++ a :: q) y₁ u (y₁ * ev s u) [] o₁ none (some f) :=
        { g₁ := G1
          g₂ := h.g₂.left
          g₃ := fun _ _ ↦ Nat.zero_le _
          c₁ := C1
          c₂ := .inl ⟨rfl, rfl⟩
          c₃ := .inr ⟨f, rfl, by simpa using j2, k3⟩
          a₁ := fun b hb ↦ ⟨sub (h.a₁ b hb).1, (h.a₁ b hb).2.1.left, Av.nil⟩
          a₂ := fun b hb ↦ by cases hb
          a₃ := fun b hb ↦ by cases hb; exact ⟨hav, j1, Av.nil⟩
          d₁₂ := fun b hb hb' ↦ by cases hb'
          d₁₃ := fun b hb hb' ↦ by cases hb'; exact n1 hb
          d₂₃ := fun b hb ↦ by cases hb }
      refine (ih _ ?_ x₀' p₂ a q _ _ _ _ _ _ _ le_rfl ?_ hst g hg).mono K fun y hy ↦ .inl ?_
      · simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega
      · simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega
      · rcases hy with hy | hy
        · exact hy.left
        · rw [hy.nil]; exact On.mid _ _ _
  · -- the edge lies between two vertices of f
    obtain ⟨u, b, t, hu, -, v1, -⟩ := K.firstcut hL
    obtain ⟨u', b', t', hu', -, -, v2⟩ := K.lastcut hR
    obtain ⟨r, rfl⟩ : u <+: p := by
      refine List.prefix_of_prefix_length_le (l₃ := p ++ [a]) (hu ▸ List.prefix_append _ _)
        (List.prefix_append _ _) ?_
      have := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    obtain ⟨r', hr'⟩ : ∃ r', u' ++ [b'] = a :: r' := by
      cases u' with
      | nil => simp only [List.nil_append, List.cons.injEq] at hu'; exact ⟨[], by simp [hu'.1]⟩
      | cons d u' =>
        simp only [List.cons_append, List.cons.injEq] at hu'
        exact ⟨u' ++ [b'], by simp [hu'.1]⟩
    have hq : a :: q = (a :: r') ++ t' := by rw [← hr', hu']; simp
    have gM : Geo s (r ++ a :: r') := by
      have h1 := h.g₁
      rw [hq, List.append_assoc, ← List.append_assoc r] at h1
      exact h1.right.left
    have e2 : x₀ * ev s (u ++ r) * ev s u' * lv s b' = x₀ * ev s u * ev s (r ++ a :: r') := by
      have := congrArg (ev s) hr'
      simp only [ev_append, ev_cons, ev_nil, mul_one] at this
      simp only [ev_append, ev_cons, mul_assoc, this]
    rw [e2] at v2
    have dM := K.vx_dist v1 v2
    rw [inv_mul_cancel_left, gM.len_eq] at dM
    have dg : 2 * len s ((x₀ * ev s u)⁻¹ * g) ≤ K.ρ f := by
      simp only [List.length_append, List.length_cons] at dM
      rcases hg with rfl | rfl
      · have := len_le s r
        rw [show (x₀ * ev s u)⁻¹ * (x₀ * ev s (u ++ r)) = ev s r by simp [mul_assoc]]
        omega
      · have := len_le s (r ++ [a])
        rw [show (x₀ * ev s u)⁻¹ * (x₀ * ev s (u ++ r) * lv s a) = ev s (r ++ [a]) by
          simp [mul_assoc]]
        simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have fin : ∀ y, K.Vx f y → len s (g⁻¹ * y) ≤ K.ρ f := by
      intro y hy
      have d1 := K.vx_dist v1 hy
      have d2 := len_mul K.gen (g⁻¹ * (x₀ * ev s u)) ((x₀ * ev s u)⁻¹ * y)
      rw [show g⁻¹ * (x₀ * ev s u) * ((x₀ * ev s u)⁻¹ * y) = g⁻¹ * y by group,
        show g⁻¹ * (x₀ * ev s u) = ((x₀ * ev s u)⁻¹ * g)⁻¹ by group, len_inv K.gen] at d2
      omega
    by_cases h2 : K.Av f y₁ s₂
    · obtain ⟨w, c, t, rfl, -, j2, -⟩ := K.firstcut (t2 h2)
      exact ⟨_, .inr (On.mid _ _ _), .inr ⟨f, hsz', fin _ j2⟩⟩
    · obtain ⟨w, c, t, rfl, -, j2, -⟩ := K.firstcut h2
      exact ⟨_, .inl (On.mid _ _ _), .inr ⟨f, hsz', fin _ j2⟩⟩

end CellSystem
end CellGeometry

namespace Thin
open Relators CellGeometry

theorem thinTriangles : ThinTriangles := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro R hR hmono hlong n x y z α β γ hα hβ hγ h1 h2 h3 hx hy hz u v huv
  have l0 := len_one hR
  rcases v with _ | ⟨a, q⟩
  · refine ⟨[], β, .inl ⟨rfl, ?_⟩⟩
    rw [List.append_nil] at huv
    subst huv
    rw [h1, ev_nil, mul_one, inv_mul_cancel, l0]; exact Nat.zero_le _
  subst huv
  have hst : (cells hR).St x (u ++ a :: q) y β z γ none none none :=
    { g₁ := hα, g₂ := hβ, g₃ := hγ
      c₁ := .inl ⟨rfl, h1⟩, c₂ := .inl ⟨rfl, h2⟩, c₃ := .inl ⟨rfl, h3⟩
      a₁ := fun b hb ↦ by cases hb
      a₂ := fun b hb ↦ by cases hb
      a₃ := fun b hb ↦ by cases hb
      d₁₂ := fun b hb ↦ by cases hb
      d₁₃ := fun b hb ↦ by cases hb
      d₂₃ := fun b hb ↦ by cases hb }
  have hbig : ∀ c, 37 ≤ (cells hR).ρ c := fun c ↦ by
    have : 1000 ≤ (cells hR).ρ c := hlong c.2
    omega
  -- each side is at most as long as the sum of the lengths of its endpoints
  have side : ∀ (p p' : HH hR) (w : Word), Geo (sg hR) w → p * ev (sg hR) w = p' →
      w.length ≤ len (sg hR) p + len (sg hR) p' := by
    intro p p' w hw hp
    have := len_mul (hgen hR) p⁻¹ p'
    rwa [len_inv (hgen hR), ← hp, inv_mul_cancel_left, hw.len_eq, hp] at this
  have s1 := side _ _ _ hα h1
  have s2 := side _ _ _ hβ h2
  have s3 := side _ _ _ hγ h3
  have bound : ∀ f : HH hR × ℕ,
      14 * rho R f.2 ≤ 24 * ((u ++ a :: q).length + β.length + γ.length) + 72 →
      rho R f.2 ≤ (R n).length := by
    intro f hf
    have hlt : (R f.2).length < (R (n + 1)).length := by
      have h4 : 14 * (R f.2).length ≤
          48 * (len (sg hR) x + len (sg hR) y + len (sg hR) z) + 72 := by
        have : 14 * (R f.2).length ≤ _ := hf
        omega
      have h5 : (14 : ℝ) * (R f.2).length ≤
          48 * (len (sg hR) x + len (sg hR) y + len (sg hR) z) + 72 := by exact_mod_cast h4
      have h6 : (1000 : ℝ) ≤ (R (n + 1)).length := by exact_mod_cast hlong (n + 1)
      have : ((R f.2).length : ℝ) < (R (n + 1)).length := by linarith
      exact_mod_cast this
    have : f.2 < n + 1 := hmono.lt_iff_lt.mp hlt
    exact hmono.monotone (by omega : f.2 ≤ n)
  obtain ⟨g, hg, hd⟩ := (cells hR).thin hbig _ _ x u a q y β z γ none none none le_rfl le_rfl hst
    (x * ev (sg hR) u) (.inl rfl)
  have hd' : len (sg hR) ((x * ev (sg hR) u)⁻¹ * g) ≤ (R n).length := by
    rcases hd with rfl | ⟨f, hf, hl⟩
    · rw [inv_mul_cancel, l0]; exact Nat.zero_le _
    · exact le_trans hl (bound f hf)
  rcases hg with ⟨u', v', e1, rfl⟩ | ⟨u', v', e1, rfl⟩
  · exact ⟨u', v', .inl ⟨e1, hd'⟩⟩
  · exact ⟨u', v', .inr ⟨e1, hd'⟩⟩

end Thin

end LacunaryHyperbolic
