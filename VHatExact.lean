/-
  Machine-checked exact determination of sat*(n, Vhat) = n + 2 for all n >= 2.

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero Mathlib,
  zero Std, zero sorry, zero native_decide; standard axioms only:
  propext, Classical.choice, Quot.sound).

  The poset Vhat (V plus an isolated point) has 4 elements {a, b, c, d} with
  a < b, a < c, b incomparable to c, and d incomparable to {a, b, c}.

  Prior art:
  - Ferrara, Kay, Kramer, Martin, Reiniger, Smith, Sullivan (2017):
    sat*(n, V) = n + 1 and general log2(n) lower bound (arXiv:1701.03010).
  - Freschi, Piga, Sharifzadeh, Treglown (2022/2023):
    general 2*sqrt(n) lower bound (arXiv:2207.03974).
  - Ivan and Jaffe (2026, arXiv:2610.06527v1, "The Bounded-Linear Dichotomy
    Holds for all 4 Point Posets"):
    n / 2 + 2 <= sat*(n, Vhat) <= n + 2 for all n >= 2, conjecturing that the
    exact value is n + 2.

  This proof confirms that conjecture completely, improving the lower bound
  from n / 2 + 2 to the exact value n + 2 for all n >= 2:
  1. Upper bound: F = {empty, [n]} union {[n] \ {i} : i in [n]} is
     Vhat-saturated of size n + 2.
  2. Unified rooted-tree exact count (tree_exact_count): for any rooted tree
     T subseteq P(root) \ {empty} with covering witnesses (Lemma count2),
     external slots OutSlots (each absorbing at most one single-deletion
     witness per minimal element of T), and minimal-element witnesses
     (Lemma minimal), we prove |T| + |OutSlots| >= |root| + 1.
     - If some gap C_s \ C_{s+1} of size >= 2 contains a minimal witness M_r
       with |M_r| >= |M|, choose such an r* minimizing the gap index s*
       (highest gap in the chain). Then C_{s*} is an extra element of T
       outside {M} union {Z_r} union {W_x : x in U* \ {r*}}, and every
       minimal-element witness W_x of U* = M_{r*} at x in U* \ {r*} must lie
       in (E_in \ {C_{s*}}) union OutSlots, giving |E_in| + |OutSlots| >= |M|.
     - Applied with OutSlots = [], this also yields sat*(n, V) >= n + 1.
  3. Strengthening of Lemma count1: in Case 3 (S \ X_k = {i}), the witness R
     cannot lie in C_Y (otherwise T has nowhere to live), so R in T_A for some
     A in A' = A \ {Abar}, and hence P_i = S in T_A \ {A}. Thus all sets in
     A' union {Y} are disjoint from {P_i}, giving
     |F \ ({empty} union T_Abar)| >= (n - |Abar|) + (1 + |A'|).
  4. Combining (2) and (3) gives |F| >= n + 2 in every inseparable case
     (|S| = 2, and |S| = 1 with N != [n]), while |S| = 1 with N = [n] reduces
     to sat*(n, V) >= n + 1. The separable induction preserves n + 2 exactly
     since sat*(1, Vhat) = 2 gives 2 + (n - 1 + 2) - 1 = n + 2.

  Main theorems:
  - VHatExact.isVHat_gives_embedding: exact injective order-embedding of Vhat.
  - VHatExact.upperFam_sat: VHatSat n (upperFam n) and (upperFam n).length = n + 2.
  - VHatExact.sat_V_ge_n_add_1: n + 1 <= F.length for all n >= 1 and V-saturated F.
  - VHatExact.sat_VHat_ge_n_add_2: n + 2 <= F.length for all n >= 2 and Vhat-saturated F.
  - VHatExact.sat_VHat_exact: exact existence and lower bound n + 2 for all n >= 2.

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace VHatExact

-- ============================================================================
-- Section 0: Small Init-only List.Nodup helpers
-- ============================================================================

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact han (hinj x a heq ▸ hx)

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

theorem nodup_erase_ok {α : Type} [BEq α] [LawfulBEq α] (a : α) {l : List α} (hnd : l.Nodup) :
    (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hxa : x == a
    · simp [hxa]; exact hxs
    · simp [hxa]
      exact ⟨fun hm => hxn (List.mem_of_mem_erase hm), ih hxs⟩

theorem length_erase_pos {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  have h1 := List.length_erase_of_mem h
  have h2 : 0 < l.length := List.length_pos_of_mem h
  omega

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => han (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih has hsub'
    have hlen := length_erase_pos ha
    simp only [List.length_cons]
    omega

theorem nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

theorem ne_of_mem_erase_nd {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (hnd : l.Nodup) (h : a ∈ l.erase b) : a ≠ b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons] at h
    by_cases hxb : x == b
    · simp [hxb] at h
      intro e; subst e
      exact hxn ((eq_of_beq hxb) ▸ h)
    · simp [hxb] at h
      cases h with
      | inl e => subst e; exact fun eq => hxb (beq_iff_eq.mpr eq)
      | inr hm => exact ih hxs hm

theorem length_map_le_of_sub {α β : Type} [DecidableEq β] (f : α → β)
    {l1 : List α} {l2 : List β}
    (hnd : l1.Nodup) (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hsub : ∀ x ∈ l1, f x ∈ l2) : l1.length ≤ l2.length := by
  have hndm : (l1.map f).Nodup := by
    clear hsub
    induction l1 with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      exact han (hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
  have hsubm : ∀ y ∈ l1.map f, y ∈ l2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hsub x hx
  have h := length_le_of_subset_nodup hndm hsubm
  rw [List.length_map] at h
  exact h

theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    intro hm
    cases List.mem_append.mp hm with
    | inl h => exact han h
    | inr h => exact hd a (List.mem_cons_self ..) h

-- ============================================================================
-- Section 1: Subsets of [n], cardinality, order relations, and posets V, Vhat
-- ============================================================================

abbrev SetN (n : Nat) := Fin n → Bool

def sEmpty (n : Nat) : SetN n := fun _ => false
def sFull (n : Nat) : SetN n := fun _ => true
def sCompl {n : Nat} (A : SetN n) : SetN n := fun k => Bool.not (A k)
def sUnion {n : Nat} (A B : SetN n) : SetN n := fun k => A k || B k
def sInter {n : Nat} (A B : SetN n) : SetN n := fun k => A k && B k
def sInsert {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then true else A k
def sErase {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then false else A k

def sub {n : Nat} (A B : SetN n) : Prop := ∀ k : Fin n, A k = true → B k = true
def ssub {n : Nat} (A B : SetN n) : Prop := sub A B ∧ A ≠ B
def comp {n : Nat} (A B : SetN n) : Prop := sub A B ∨ sub B A
def inc {n : Nat} (A B : SetN n) : Prop := ¬ sub A B ∧ ¬ sub B A
def diffSingle {n : Nat} (A B : SetN n) (i : Fin n) : Prop :=
  A i = true ∧ B i = false ∧ ∀ k : Fin n, A k = true → k ≠ i → B k = true

theorem sExt {n : Nat} {A B : SetN n} (h : ∀ k, A k = B k) : A = B := funext h

-- Decidable equality on SetN n (finite domain Fin n)
instance setNDecEq {n : Nat} : DecidableEq (SetN n) := fun A B =>
  if h : ∀ k : Fin n, A k = B k then isTrue (sExt h)
  else isFalse (fun heq => h (fun _ => heq ▸ rfl))

theorem sub_refl {n : Nat} (A : SetN n) : sub A A := fun _ h => h
theorem sub_trans {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : sub B C) : sub A C :=
  fun k hk => h2 k (h1 k hk)

theorem sub_antisymm {n : Nat} {A B : SetN n} (h1 : sub A B) (h2 : sub B A) : A = B := by
  apply sExt; intro k
  cases hA : A k <;> cases hB : B k
  · rfl
  · have := h2 k hB; rw [hA] at this; cases this
  · have := h1 k hA; rw [hB] at this; cases this
  · rfl

theorem eq_or_ssub_of_sub {n : Nat} {A B : SetN n} (h : sub A B) : A = B ∨ ssub A B := by
  by_cases heq : A = B
  · exact Or.inl heq
  · exact Or.inr ⟨h, heq⟩

theorem ssub_trans {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2.1, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2.1))⟩

theorem ssub_of_ssub_of_sub {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : sub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2))⟩

theorem ssub_of_sub_of_ssub {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1 h2.1, fun heq => h2.2 (sub_antisymm h2.1 (heq ▸ h1))⟩

theorem ssub_irrefl {n : Nat} (A : SetN n) : ¬ ssub A A := fun h => h.2 rfl
theorem ssub_asymm {n : Nat} {A B : SetN n} (h1 : ssub A B) (h2 : ssub B A) : False :=
  h1.2 (sub_antisymm h1.1 h2.1)

theorem inc_symm {n : Nat} {A B : SetN n} (h : inc A B) : inc B A := ⟨h.2, h.1⟩
theorem inc_ne {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ B := fun heq => h.1 (heq ▸ sub_refl A)
theorem comp_symm {n : Nat} {A B : SetN n} (h : comp A B) : comp B A := h.symm
theorem comp_refl {n : Nat} (A : SetN n) : comp A A := Or.inl (sub_refl A)

theorem trichotomy {n : Nat} (A B : SetN n) :
    A = B ∨ ssub A B ∨ ssub B A ∨ inc A B := by
  by_cases h1 : sub A B
  · by_cases h2 : sub B A
    · exact Or.inl (sub_antisymm h1 h2)
    · exact Or.inr (Or.inl ⟨h1, fun heq => h2 (heq ▸ sub_refl A)⟩)
  · by_cases h2 : sub B A
    · exact Or.inr (Or.inr (Or.inl ⟨h2, fun heq => h1 (heq ▸ sub_refl A)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem inc_or_comp {n : Nat} (A B : SetN n) : comp A B ∨ inc A B := by
  by_cases h1 : sub A B
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : sub B A
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h1, h2⟩

theorem not_sub_exists {n : Nat} {A B : SetN n} (h : ¬ sub A B) :
    ∃ k : Fin n, A k = true ∧ B k = false := by
  by_cases hex : ∃ k : Fin n, A k = true ∧ B k = false
  · exact hex
  · exfalso; apply h; intro k hk
    cases hB : B k
    · exact False.elim (hex ⟨k, hk, hB⟩)
    · rfl

theorem ssub_exists {n : Nat} {A B : SetN n} (h : ssub A B) :
    ∃ k : Fin n, A k = false ∧ B k = true := by
  obtain ⟨k, hBk, hAk⟩ := not_sub_exists (fun hBA => h.2 (sub_antisymm h.1 hBA))
  exact ⟨k, hAk, hBk⟩

theorem sub_empty {n : Nat} (A : SetN n) : sub (sEmpty n) A := fun _ hk => nomatch hk
theorem sub_full {n : Nat} (A : SetN n) : sub A (sFull n) := fun _ _ => rfl
theorem ne_empty_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sEmpty n :=
  fun heq => h.1 (heq ▸ sub_empty B)
theorem ne_full_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sFull n :=
  fun heq => h.2 (heq ▸ sub_full B)
theorem ne_empty_of_true {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) : A ≠ sEmpty n := by
  intro heq; rw [heq] at h; cases h
theorem ne_full_of_false {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) : A ≠ sFull n := by
  intro heq; rw [heq] at h; cases h

theorem empty_ne_full {n : Nat} (hn : 1 ≤ n) : sEmpty n ≠ sFull n := by
  intro heq
  have h := congrFun heq ⟨0, hn⟩
  cases h

theorem diffSingle_ne {n : Nat} {A B : SetN n} {i : Fin n} (h : diffSingle A B i) : A ≠ B := by
  intro heq; have h1 := h.1; rw [heq, h.2.1] at h1; cases h1

theorem diffSingle_inj {n : Nat} {A B : SetN n} {i j : Fin n}
    (h1 : diffSingle A B i) (h2 : diffSingle A B j) : i = j := by
  by_cases heq : i = j
  · exact heq
  · exfalso
    have hBi := h2.2.2 i h1.1 heq
    rw [h1.2.1] at hBi; cases hBi

theorem diffSingle_inc_of_ne {n : Nat} {U W1 W2 : SetN n} {x1 x2 : Fin n}
    (h1 : diffSingle U W1 x1) (h2 : diffSingle U W2 x2) (hne : x1 ≠ x2) : inc W1 W2 := by
  constructor
  · intro hs
    have hx2 := h1.2.2 x2 h2.1 hne.symm
    have := hs x2 hx2
    rw [h2.2.1] at this; cases this
  · intro hs
    have hx1 := h2.2.2 x1 h1.1 hne
    have := hs x1 hx1
    rw [h1.2.1] at this; cases this

theorem diffSingle_of_inc_sub_insert {n : Nat} {A B : SetN n} {i : Fin n}
    (hinc : inc A B) (hsub : sub A (sInsert B i)) : diffSingle A B i := by
  refine ⟨?_, ?_, ?_⟩
  · cases hAi : A i
    · exfalso; apply hinc.1; intro k hk
      have := hsub k hk
      by_cases hki : k = i
      · rw [hki, hAi] at hk; cases hk
      · simp [sInsert, hki] at this; exact this
    · rfl
  · cases hBi : B i
    · rfl
    · exfalso; apply hinc.1; intro k hk
      have := hsub k hk
      by_cases hki : k = i
      · rw [hki]; exact hBi
      · simp [sInsert, hki] at this; exact this
  · intro k hk hne
    have := hsub k hk
    simp [sInsert, hne] at this; exact this

theorem diffSingle_of_inc_erase_sub {n : Nat} {A B : SetN n} {i : Fin n}
    (hinc : inc A B) (hsub : sub (sErase A i) B) : diffSingle A B i := by
  refine ⟨?_, ?_, ?_⟩
  · cases hAi : A i
    · exfalso; apply hinc.1; intro k hk
      apply hsub k
      by_cases hki : k = i
      · rw [hki, hAi] at hk; cases hk
      · simp [sErase, hki]; exact hk
    · rfl
  · cases hBi : B i
    · rfl
    · exfalso; apply hinc.1; intro k hk
      by_cases hki : k = i
      · rw [hki]; exact hBi
      · apply hsub k; simp [sErase, hki]; exact hk
  · intro k hk hne
    apply hsub k; simp [sErase, hne]; exact hk

theorem sub_insert_self {n : Nat} (A : SetN n) (i : Fin n) : sub A (sInsert A i) := by
  intro k hk; by_cases hki : k = i <;> simp [sInsert, hki, hk]

theorem sub_erase_self {n : Nat} (A : SetN n) (i : Fin n) : sub (sErase A i) A := by
  intro k hk; by_cases hki : k = i
  · simp [sErase, hki] at hk
  · simp [sErase, hki] at hk; exact hk

theorem ssub_insert {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) :
    ssub A (sInsert A i) := by
  refine ⟨sub_insert_self A i, fun heq => ?_⟩
  have := congrFun heq i; simp [sInsert, h] at this

theorem ssub_erase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    ssub (sErase A i) A := by
  refine ⟨sub_erase_self A i, fun heq => ?_⟩
  have := congrFun heq i; simp [sErase, h] at this

theorem sub_insert_of_sub {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A B) (h2 : B i = true) : sub (sInsert A i) B := by
  intro k hk
  by_cases hki : k = i
  · rw [hki]; exact h2
  · simp [sInsert, hki] at hk; exact h1 k hk

theorem sub_of_sub_insert_false {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A (sInsert B i)) (h2 : A i = false) : sub A B := by
  intro k hk
  have := h1 k hk
  by_cases hki : k = i
  · rw [hki, h2] at hk; cases hk
  · simp [sInsert, hki] at this; exact this

theorem sub_of_erase_sub_true {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub (sErase A i) B) (h2 : B i = true) : sub A B := by
  intro k hk
  by_cases hki : k = i
  · rw [hki]; exact h2
  · apply h1 k; simp [sErase, hki]; exact hk

theorem sub_erase_of_sub_false {n : Nat} {A B : SetN n} {i : Fin n}
    (h1 : sub A B) (h2 : A i = false) : sub A (sErase B i) := by
  intro k hk
  by_cases hki : k = i
  · rw [hki, h2] at hk; cases hk
  · simp [sErase, hki]; exact h1 k hk

theorem ssub_insert_of_ssub_ne {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (_hAi : A i = false) (hBi : B i = true)
    (hne : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i) : ssub (sInsert A i) B := by
  refine ⟨sub_insert_of_sub hsub hBi, ?_⟩
  obtain ⟨j, hAj, hBj, hji⟩ := hne
  intro heq
  have := congrFun heq j
  simp [sInsert, hji, hAj, hBj] at this

theorem ssub_erase_of_ssub_ne {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (hAi : A i = false) (_hBi : B i = true)
    (hne : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i) : ssub A (sErase B i) := by
  refine ⟨sub_erase_of_sub_false hsub hAi, ?_⟩
  obtain ⟨j, hAj, hBj, hji⟩ := hne
  intro heq
  have := congrFun heq j
  simp [sErase, hji, hAj, hBj] at this

theorem gap_eq_single_or_two {n : Nat} {A B : SetN n} {i : Fin n}
    (hsub : sub A B) (_hAi : A i = false) (hBi : B i = true) :
    B = sInsert A i ∨ ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i := by
  by_cases h : ∃ j : Fin n, A j = false ∧ B j = true ∧ j ≠ i
  · exact Or.inr h
  · left
    apply sExt; intro k
    by_cases hki : k = i
    · rw [hki]; simp [sInsert, hBi]
    · simp only [sInsert, hki, ite_false]
      cases hAk : A k <;> cases hBk : B k
      · rfl
      · exact False.elim (h ⟨k, hAk, hBk, hki⟩)
      · have := hsub k hAk; rw [hBk] at this; cases this
      · rfl

abbrev sCard {n : Nat} (A : SetN n) : Nat := (List.finRange n).countP (fun k => A k)

theorem sCard_le_n {n : Nat} (A : SetN n) : sCard A ≤ n := by
  have h := List.countP_le_length (p := fun k : Fin n => A k) (l := List.finRange n)
  simpa [List.length_finRange] using h

theorem sCard_empty (n : Nat) : sCard (sEmpty n) = 0 := by
  unfold sCard sEmpty
  simp

theorem sCard_full (n : Nat) : sCard (sFull n) = n := by
  unfold sCard sFull
  simp [List.length_finRange]

theorem sCard_eq_zero_iff {n : Nat} {A : SetN n} : sCard A = 0 ↔ A = sEmpty n := by
  constructor
  · intro h
    apply sExt; intro k
    have hz := List.countP_eq_zero.mp h k (List.mem_finRange k)
    cases hAk : A k
    · rfl
    · simp [hAk] at hz
  · intro h; rw [h]; exact sCard_empty n

theorem sCard_pos_of_true {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    0 < sCard A := by
  apply Nat.pos_of_ne_zero
  intro hz
  have := sCard_eq_zero_iff.mp hz
  rw [this] at h; cases h

theorem countP_mono {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a
    · simp; omega
    · simp; omega
    · have := h a (List.mem_cons_self ..) hp; rw [hq] at this; cases this
    · simp; omega

theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} {w : α}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hw : w ∈ l) (hpw : p w = false) (hqw : q w = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases hw
  | cons a as ih =>
    simp only [List.countP_cons]
    cases List.mem_cons.mp hw with
    | inl heq =>
      subst heq
      have hle := countP_mono (fun x hx => h x (List.mem_cons_of_mem w hx))
      simp [hpw, hqw]; omega
    | inr hmem =>
      have hlt := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hmem
      cases hp : p a <;> cases hq : q a
      · simp; omega
      · simp; omega
      · have := h a (List.mem_cons_self ..) hp; rw [hq] at this; cases this
      · simp; omega

theorem sCard_le_of_sub {n : Nat} {A B : SetN n} (h : sub A B) : sCard A ≤ sCard B :=
  countP_mono (fun k _ hk => h k hk)

theorem sCard_lt_of_ssub {n : Nat} {A B : SetN n} (h : ssub A B) : sCard A < sCard B := by
  obtain ⟨w, hAw, hBw⟩ := ssub_exists h
  exact countP_lt (fun k _ hk => h.1 k hk) (List.mem_finRange w) hAw hBw

theorem countP_update_true {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {w : α}
    (hnd : l.Nodup) (hw : w ∈ l) (hpw : p w = false) :
    l.countP (fun x => if x = w then true else p x) = l.countP p + 1 := by
  induction l with
  | nil => cases hw
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    cases List.mem_cons.mp hw with
    | inl heq =>
      subst heq
      have hsame : as.countP (fun x => if x = w then true else p x) = as.countP p := by
        apply List.countP_congr
        intro x hx
        have hne : x ≠ w := fun h => han (h ▸ hx)
        simp [hne]
      rw [hsame]; simp [hpw]
    | inr hmem =>
      have hne : a ≠ w := fun h => han (h ▸ hmem)
      have ih' := ih has hmem
      have hcongr : (if a = w then true else p a) = p a := by simp [hne]
      rw [hcongr, ih']
      cases p a <;> simp <;> omega

theorem sCard_insert {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) :
    sCard (sInsert A i) = sCard A + 1 :=
  countP_update_true (List.nodup_finRange n) (List.mem_finRange i) h

theorem sCard_erase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    sCard (sErase A i) + 1 = sCard A := by
  have heq : sInsert (sErase A i) i = A := by
    apply sExt; intro k; by_cases hki : k = i
    · rw [hki]; simp [sInsert, h]
    · simp [sInsert, sErase, hki]
  have hfi : sErase A i i = false := by simp [sErase]
  have hc := sCard_insert hfi
  rw [heq] at hc
  exact hc.symm

theorem memList_length_eq_sCard {n : Nat} (A : SetN n) :
    ((List.finRange n).filter (fun k => A k)).length = sCard A :=
  List.countP_eq_length_filter .. |>.symm

theorem complList_length {n : Nat} (A : SetN n) :
    ((List.finRange n).filter (fun k => Bool.not (A k))).length + sCard A = n := by
  have hpart : ∀ (l : List (Fin n)),
      l.countP (fun k => Bool.not (A k)) + l.countP (fun k => A k) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons, List.length_cons]
      cases A a <;> simp <;> omega
  have h := hpart (List.finRange n)
  rw [List.length_finRange, List.countP_eq_length_filter] at h
  exact h

theorem diffList_length {n : Nat} {A B : SetN n} (h : sub B A) :
    ((List.finRange n).filter (fun k => A k && Bool.not (B k))).length + sCard B = sCard A := by
  have hpart : ∀ (l : List (Fin n)),
      l.countP (fun k => A k && Bool.not (B k)) + l.countP (fun k => B k) =
      l.countP (fun k => A k) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.countP_cons]
      cases hA : A a <;> cases hB : B a
      · simp; omega
      · have := h a hB; rw [hA] at this; cases this
      · simp; omega
      · simp; omega
  have hp := hpart (List.finRange n)
  rw [List.countP_eq_length_filter] at hp
  exact hp

-- Complement duality helper
theorem sCompl_invol {n : Nat} (A : SetN n) : sCompl (sCompl A) = A := by
  apply sExt; intro k; simp [sCompl]

theorem sCompl_inj {n : Nat} {A B : SetN n} (h : sCompl A = sCompl B) : A = B := by
  rw [← sCompl_invol A, ← sCompl_invol B, h]

theorem sub_sCompl_iff {n : Nat} {A B : SetN n} : sub (sCompl B) (sCompl A) ↔ sub A B := by
  constructor
  · intro h k hk
    cases hB : B k
    · have := h k (by simp [sCompl, hB]); simp [sCompl, hk] at this
    · rfl
  · intro h k hk
    cases hA : A k
    · simp [sCompl, hA]
    · have := h k hA; simp [sCompl, this] at hk

theorem ssub_sCompl_iff {n : Nat} {A B : SetN n} : ssub (sCompl B) (sCompl A) ↔ ssub A B :=
  ⟨fun ⟨hs, hn⟩ => ⟨sub_sCompl_iff.mp hs, fun e => hn (by rw [e])⟩,
   fun ⟨hs, hn⟩ => ⟨sub_sCompl_iff.mpr hs, fun e => hn (sCompl_inj e).symm⟩⟩

theorem inc_sCompl_iff {n : Nat} {A B : SetN n} : inc (sCompl B) (sCompl A) ↔ inc A B :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun hs => h1 (sub_sCompl_iff.mpr hs), fun hs => h2 (sub_sCompl_iff.mpr hs)⟩,
   fun ⟨h1, h2⟩ => ⟨fun hs => h1 (sub_sCompl_iff.mp hs), fun hs => h2 (sub_sCompl_iff.mp hs)⟩⟩

-- Definitions of V, Vhat, and induced saturation
def isV {n : Nat} (a b c : SetN n) : Prop :=
  ssub a b ∧ ssub a c ∧ inc b c

def isVHat {n : Nat} (a b c d : SetN n) : Prop :=
  isV a b c ∧ inc d a ∧ inc d b ∧ inc d c

theorem isVHat_gives_embedding {n : Nat} {a b c d : SetN n} (h : isVHat a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ssub a b ∧ ssub a c ∧ inc b c ∧ inc d a ∧ inc d b ∧ inc d c :=
  ⟨h.1.1.2, h.1.2.1.2, inc_ne (inc_symm h.2.1), inc_ne h.1.2.2,
   inc_ne (inc_symm h.2.2.1), inc_ne (inc_symm h.2.2.2),
   h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩

def VFree {n : Nat} (F : List (SetN n)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ isV a b c

def VSat {n : Nat} (F : List (SetN n)) : Prop :=
  F.Nodup ∧ VFree F ∧ ∀ X : SetN n, X ∉ F → ¬ VFree (X :: F)

def VHatFree {n : Nat} (F : List (SetN n)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ¬ isVHat a b c d

def VHatSat {n : Nat} (F : List (SetN n)) : Prop :=
  F.Nodup ∧ VHatFree F ∧ ∀ X : SetN n, X ∉ F → ¬ VHatFree (X :: F)

theorem vhat_of_add {n : Nat} {F : List (SetN n)} (hfree : VHatFree F)
    (hsat : ∀ X : SetN n, X ∉ F → ¬ VHatFree (X :: F))
    {X : SetN n} (hX : X ∉ F) :
    (∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isVHat X b c d) ∨
    (∃ a ∈ F, ∃ c ∈ F, ∃ d ∈ F, isVHat a X c d) ∨
    (∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, isVHat a b c X) := by
  by_cases h1 : ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isVHat X b c d
  · exact Or.inl h1
  · by_cases h2 : ∃ a ∈ F, ∃ c ∈ F, ∃ d ∈ F, isVHat a X c d
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, isVHat a b c X
      · exact Or.inr (Or.inr h3)
      · exfalso; apply hsat X hX
        intro a ha b hb c hc d hd hv
        have ha' : a = X ∨ a ∈ F := List.mem_cons.mp ha
        have hb' : b = X ∨ b ∈ F := List.mem_cons.mp hb
        have hc' : c = X ∨ c ∈ F := List.mem_cons.mp hc
        have hd' : d = X ∨ d ∈ F := List.mem_cons.mp hd
        have hab := hv.1.1.2
        have hac := hv.1.2.1.2
        have had := inc_ne (inc_symm hv.2.1)
        have hbc := inc_ne hv.1.2.2
        have hbd := inc_ne (inc_symm hv.2.2.1)
        have hcd := inc_ne (inc_symm hv.2.2.2)
        cases ha' with
        | inl ea =>
          subst ea
          have hbF := hb'.resolve_left (Ne.symm hab)
          have hcF := hc'.resolve_left (Ne.symm hac)
          have hdF := hd'.resolve_left (Ne.symm had)
          exact h1 ⟨b, hbF, c, hcF, d, hdF, hv⟩
        | inr haF =>
          cases hb' with
          | inl eb =>
            subst eb
            have hcF := hc'.resolve_left (Ne.symm hbc)
            have hdF := hd'.resolve_left (Ne.symm hbd)
            exact h2 ⟨a, haF, c, hcF, d, hdF, hv⟩
          | inr hbF =>
            cases hc' with
            | inl ec =>
              subst ec
              have hdF := hd'.resolve_left (Ne.symm hcd)
              exact h2 ⟨a, haF, b, hbF, d, hdF, ⟨⟨hv.1.2.1, hv.1.1, inc_symm hv.1.2.2⟩, hv.2.1, hv.2.2.2, hv.2.2.1⟩⟩
            | inr hcF =>
              cases hd' with
              | inl ed =>
                subst ed
                exact h3 ⟨a, haF, b, hbF, c, hcF, hv⟩
              | inr hdF =>
                exact hfree a haF b hbF c hcF d hdF hv

theorem v_of_add {n : Nat} {F : List (SetN n)} (hfree : VFree F)
    (hsat : ∀ X : SetN n, X ∉ F → ¬ VFree (X :: F))
    {X : SetN n} (hX : X ∉ F) :
    (∃ b ∈ F, ∃ c ∈ F, isV X b c) ∨
    (∃ a ∈ F, ∃ c ∈ F, isV a X c) := by
  by_cases h1 : ∃ b ∈ F, ∃ c ∈ F, isV X b c
  · exact Or.inl h1
  · by_cases h2 : ∃ a ∈ F, ∃ c ∈ F, isV a X c
    · exact Or.inr h2
    · exfalso; apply hsat X hX
      intro a ha b hb c hc hv
      have ha' := List.mem_cons.mp ha
      have hb' := List.mem_cons.mp hb
      have hc' := List.mem_cons.mp hc
      cases ha' with
      | inl ea =>
        subst ea
        exact h1 ⟨b, hb'.resolve_left (Ne.symm hv.1.2), c, hc'.resolve_left (Ne.symm hv.2.1.2), hv⟩
      | inr haF =>
        cases hb' with
        | inl eb =>
          subst eb
          exact h2 ⟨a, haF, c, hc'.resolve_left (Ne.symm (inc_ne hv.2.2)), hv⟩
        | inr hbF =>
          cases hc' with
          | inl ec =>
            subst ec
            exact h2 ⟨a, haF, b, hbF, ⟨hv.2.1, hv.1, inc_symm hv.2.2⟩⟩
          | inr hcF =>
            exact hfree a haF b hbF c hcF hv

-- ============================================================================
-- Section 2: Upper bound sat*(n, Vhat) <= n + 2 for all n >= 2
-- ============================================================================

def antiSingle {n : Nat} (i : Fin n) : SetN n := fun k => decide (k ≠ i)

def upperFam (n : Nat) : List (SetN n) :=
  sEmpty n :: sFull n :: (List.finRange n).map antiSingle

theorem upperFam_length (n : Nat) : (upperFam n).length = n + 2 := by
  simp [upperFam, List.length_finRange]

theorem upperFam_nodup {n : Nat} (hn : 2 ≤ n) : (upperFam n).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · intro hm
    cases List.mem_cons.mp hm with
    | inl h => exact empty_ne_full (by omega) h
    | inr h =>
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hji : j ≠ i := by
        intro heq
        have hv : (i.val + 1) % n = i.val := congrArg Fin.val heq
        have hi_lt : i.val < n := i.isLt
        by_cases hc : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hc] at hv; omega
        · have heq' : i.val + 1 = n := by omega
          rw [heq', Nat.mod_self] at hv; omega
      have hval := congrFun hi j
      simp [antiSingle, sEmpty, hji] at hval
  · intro hm
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    have hval := congrFun hi i
    simp [antiSingle, sFull] at hval
  · apply nodup_map_inj _ (List.nodup_finRange n)
    intro i j heq
    have hval := congrFun heq i
    simp [antiSingle] at hval
    exact hval

theorem upperFam_free {n : Nat} : VHatFree (upperFam n) := by
  intro a ha b hb c hc d hd hv
  have nd_inc := hv.2.1
  have na_empty : a ≠ sEmpty n := ne_empty_of_inc (inc_symm nd_inc)
  have na_full : a ≠ sFull n := ne_full_of_ssub hv.1.1
  have nb_empty : b ≠ sEmpty n := ne_empty_of_inc hv.1.2.2
  have nb_full : b ≠ sFull n := ne_full_of_inc (inc_symm hv.2.2.1)
  have ha_as : ∃ i : Fin n, a = antiSingle i := by
    rcases List.mem_cons.mp ha with rfl | h
    · exact False.elim (na_empty rfl)
    · rcases List.mem_cons.mp h with rfl | h2
      · exact False.elim (na_full rfl)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2; exact ⟨i, rfl⟩
  have hb_as : ∃ j : Fin n, b = antiSingle j := by
    rcases List.mem_cons.mp hb with rfl | h
    · exact False.elim (nb_empty rfl)
    · rcases List.mem_cons.mp h with rfl | h2
      · exact False.elim (nb_full rfl)
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2; exact ⟨j, rfl⟩
  obtain ⟨i, rfl⟩ := ha_as
  obtain ⟨j, rfl⟩ := hb_as
  have hsub := hv.1.1.1
  have hne : i ≠ j := fun e => hv.1.1.2 (by rw [e])
  have hval := hsub j (by simp [antiSingle, hne.symm])
  simp [antiSingle] at hval
where
  ne_full_of_ssub {m : Nat} {x y : SetN m} (h : ssub x y) : x ≠ sFull m := by
    intro e; rw [e] at h; exact h.2 (sub_antisymm (sub_full y) h.1).symm

theorem upperFam_sat {n : Nat} (hn : 2 ≤ n) :
    VHatSat (upperFam n) ∧ (upperFam n).length = n + 2 := by
  refine ⟨⟨upperFam_nodup hn, upperFam_free, ?_⟩, upperFam_length n⟩
  intro X hX hfree
  have hne_empty : X ≠ sEmpty n := fun e => hX (e ▸ List.mem_cons_self ..)
  have hne_full : X ≠ sFull n := fun e => hX (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hnot_as : ∀ i : Fin n, X ≠ antiSingle i := fun i e =>
    hX (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  obtain ⟨k, hXk⟩ : ∃ k : Fin n, X k = true := by
    have ⟨k, _, hk⟩ := ssub_exists (show ssub (sEmpty n) X from ⟨sub_empty X, hne_empty.symm⟩)
    exact ⟨k, hk⟩
  obtain ⟨i, hXi⟩ : ∃ i : Fin n, X i = false := by
    have ⟨i, hi, _⟩ := ssub_exists (show ssub X (sFull n) from ⟨sub_full X, hne_full⟩)
    exact ⟨i, hi⟩
  have hex_j : ∃ j : Fin n, X j = false ∧ j ≠ i := by
    by_cases h : ∃ j : Fin n, X j = false ∧ j ≠ i
    · exact h
    · exfalso; apply hnot_as i
      apply sExt; intro m
      by_cases hmi : m = i
      · rw [hmi]; simp [antiSingle, hXi]
      · simp [antiSingle, hmi]
        cases hXm : X m
        · exact False.elim (h ⟨m, hXm, hmi⟩)
        · rfl
  obtain ⟨j, hXj, hji⟩ := hex_j
  have hki : k ≠ i := fun e => by rw [e, hXi] at hXk; cases hXk
  have hkj : k ≠ j := fun e => by rw [e, hXj] at hXk; cases hXk
  have hsub_i : ssub X (antiSingle i) := by
    refine ⟨fun m hm => ?_, fun e => by rw [e] at hXj; simp [antiSingle, hji] at hXj⟩
    simp [antiSingle]; intro e; rw [e, hXi] at hm; cases hm
  have hsub_j : ssub X (antiSingle j) := by
    refine ⟨fun m hm => ?_, fun e => by rw [e] at hXi; simp [antiSingle, hji.symm] at hXi⟩
    simp [antiSingle]; intro e; rw [e, hXj] at hm; cases hm
  have hinc_ij : inc (antiSingle i) (antiSingle j) := by
    constructor
    · intro hs; have := hs j (by simp [antiSingle, hji]); simp [antiSingle] at this
    · intro hs; have := hs i (by simp [antiSingle, hji.symm]); simp [antiSingle] at this
  have hinc_kX : inc (antiSingle k) X := by
    constructor
    · intro hs; have := hs i (by simp [antiSingle, hki.symm]); rw [hXi] at this; cases this
    · intro hs; have := hs k hXk; simp [antiSingle] at this
  have hinc_ki : inc (antiSingle k) (antiSingle i) := by
    constructor
    · intro hs; have := hs i (by simp [antiSingle, hki.symm]); simp [antiSingle] at this
    · intro hs; have := hs k (by simp [antiSingle, hki]); simp [antiSingle] at this
  have hinc_kj : inc (antiSingle k) (antiSingle j) := by
    constructor
    · intro hs; have := hs j (by simp [antiSingle, hkj.symm]); simp [antiSingle] at this
    · intro hs; have := hs k (by simp [antiSingle, hkj]); simp [antiSingle] at this
  have hmem : ∀ m : Fin n, antiSingle m ∈ X :: upperFam n := fun m =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)))
  exact hfree X (List.mem_cons_self ..) (antiSingle i) (hmem i) (antiSingle j) (hmem j)
    (antiSingle k) (hmem k) ⟨⟨hsub_i, hsub_j, hinc_ij⟩, hinc_kX, hinc_ki, hinc_kj⟩

-- ============================================================================
-- Section 3: Chain / minimal / covering helpers on finite lists of sets
-- ============================================================================

theorem exists_minimal_below {n : Nat} {L : List (SetN n)} {X : SetN n} (hX : X ∈ L) :
    ∃ M ∈ L, sub M X ∧ ∀ Y ∈ L, ¬ ssub Y M := by
  suffices h : ∀ k : Nat, ∀ A ∈ L, sCard A ≤ k →
      ∃ M ∈ L, sub M A ∧ ∀ Y ∈ L, ¬ ssub Y M by
    exact h (sCard X) X hX (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro A hA hle
    refine ⟨A, hA, sub_refl A, fun Y _ hss => ?_⟩
    have := sCard_lt_of_ssub hss
    omega
  | succ k ih =>
    intro A hA hle
    by_cases hmin : ∀ Y ∈ L, ¬ ssub Y A
    · exact ⟨A, hA, sub_refl A, hmin⟩
    · have hex : ∃ Y ∈ L, ssub Y A := by
        by_cases hh : ∃ Y ∈ L, ssub Y A
        · exact hh
        · exfalso; apply hmin; intro Y hY hss; exact hh ⟨Y, hY, hss⟩
      obtain ⟨Y, hY, hss⟩ := hex
      have hlt := sCard_lt_of_ssub hss
      obtain ⟨M, hM, hMY, hMmin⟩ := ih Y hY (by omega)
      exact ⟨M, hM, sub_trans hMY hss.1, hMmin⟩

theorem exists_maximal_above {n : Nat} {L : List (SetN n)} {X : SetN n} (hX : X ∈ L) :
    ∃ M ∈ L, sub X M ∧ ∀ Y ∈ L, ¬ ssub M Y := by
  suffices h : ∀ k : Nat, ∀ A ∈ L, n - sCard A ≤ k →
      ∃ M ∈ L, sub A M ∧ ∀ Y ∈ L, ¬ ssub M Y by
    exact h (n - sCard X) X hX (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro A hA hle
    refine ⟨A, hA, sub_refl A, fun Y _ hss => ?_⟩
    have h1 := sCard_lt_of_ssub hss
    have h2 := sCard_le_n Y
    omega
  | succ k ih =>
    intro A hA hle
    by_cases hmax : ∀ Y ∈ L, ¬ ssub A Y
    · exact ⟨A, hA, sub_refl A, hmax⟩
    · have hex : ∃ Y ∈ L, ssub A Y := by
        by_cases hh : ∃ Y ∈ L, ssub A Y
        · exact hh
        · exfalso; apply hmax; intro Y hY hss; exact hh ⟨Y, hY, hss⟩
      obtain ⟨Y, hY, hss⟩ := hex
      have h1 := sCard_lt_of_ssub hss
      have h2 := sCard_le_n Y
      obtain ⟨M, hM, hYM, hMmax⟩ := ih Y hY (by omega)
      exact ⟨M, hM, sub_trans hss.1 hYM, hMmax⟩

theorem exists_covered_by {n : Nat} {L : List (SetN n)} {C E : SetN n}
    (hE : E ∈ L) (hss : ssub E C) :
    ∃ B ∈ L, sub E B ∧ ssub B C ∧ ∀ D ∈ L, sub B D → sub D C → D = B ∨ D = C := by
  suffices h : ∀ k : Nat, ∀ B ∈ L, ssub B C → sCard C - sCard B ≤ k →
      ∃ B' ∈ L, sub B B' ∧ ssub B' C ∧ ∀ D ∈ L, sub B' D → sub D C → D = B' ∨ D = C by
    exact h (sCard C - sCard E) E hE hss (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro B hB hBC hle
    have := sCard_lt_of_ssub hBC; omega
  | succ k ih =>
    intro B hB hBC hle
    by_cases hcov : ∀ D ∈ L, sub B D → sub D C → D = B ∨ D = C
    · exact ⟨B, hB, sub_refl B, hBC, hcov⟩
    · have hex : ∃ D ∈ L, ssub B D ∧ ssub D C := by
        by_cases hh : ∃ D ∈ L, ssub B D ∧ ssub D C
        · exact hh
        · exfalso; apply hcov; intro D hD hBD hDC
          cases eq_or_ssub_of_sub hBD with
          | inl e => exact Or.inl e.symm
          | inr s1 =>
            cases eq_or_ssub_of_sub hDC with
            | inl e => exact Or.inr e
            | inr s2 => exact False.elim (hh ⟨D, hD, s1, s2⟩)
      obtain ⟨D, hD, hBD, hDC⟩ := hex
      have h1 := sCard_lt_of_ssub hBD
      have h2 := sCard_lt_of_ssub hDC
      obtain ⟨B', hB', hDB', hB'C, hB'cov⟩ := ih D hD hDC (by omega)
      exact ⟨B', hB', sub_trans hBD.1 hDB', hB'C, hB'cov⟩

theorem exists_covering_above {n : Nat} {L : List (SetN n)} {C E : SetN n}
    (hE : E ∈ L) (hss : ssub C E) :
    ∃ B ∈ L, ssub C B ∧ sub B E ∧ ∀ D ∈ L, sub C D → sub D B → D = C ∨ D = B := by
  suffices h : ∀ k : Nat, ∀ B ∈ L, ssub C B → sCard B - sCard C ≤ k →
      ∃ B' ∈ L, ssub C B' ∧ sub B' B ∧ ∀ D ∈ L, sub C D → sub D B' → D = C ∨ D = B' by
    exact h (sCard E - sCard C) E hE hss (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro B hB hCB hle
    have := sCard_lt_of_ssub hCB; omega
  | succ k ih =>
    intro B hB hCB hle
    by_cases hcov : ∀ D ∈ L, sub C D → sub D B → D = C ∨ D = B
    · exact ⟨B, hB, hCB, sub_refl B, hcov⟩
    · have hex : ∃ D ∈ L, ssub C D ∧ ssub D B := by
        by_cases hh : ∃ D ∈ L, ssub C D ∧ ssub D B
        · exact hh
        · exfalso; apply hcov; intro D hD hCD hDB
          cases eq_or_ssub_of_sub hCD with
          | inl e => exact Or.inl e.symm
          | inr s1 =>
            cases eq_or_ssub_of_sub hDB with
            | inl e => exact Or.inr e
            | inr s2 => exact False.elim (hh ⟨D, hD, s1, s2⟩)
      obtain ⟨D, hD, hCD, hDB⟩ := hex
      have h1 := sCard_lt_of_ssub hCD
      have h2 := sCard_lt_of_ssub hDB
      obtain ⟨B', hB', hCB', hB'D, hB'cov⟩ := ih D hD hCD (by omega)
      exact ⟨B', hB', hCB', sub_trans hB'D hDB.1, hB'cov⟩

-- A gap-witnessed covering chain stored top-down: C_0 ⊃ C_1 ⊃ ... ⊃ C_l = M
-- `chain = [C_0, ..., C_l]`, non-empty, strictly decreasing, each step covered in T,
-- with witness Z_r in T for every r in C_s \ C_{s+1}.
def IsCovStep {n : Nat} (T : List (SetN n)) (C B : SetN n) : Prop :=
  ssub B C ∧ (∀ D ∈ T, sub B D → sub D C → D = B ∨ D = C) ∧
  ∀ r : Fin n, C r = true → B r = false → ∃ Z ∈ T, diffSingle Z B r

inductive CovChain {n : Nat} (T : List (SetN n)) : SetN n → SetN n → List (SetN n) → Prop
  | single {M : SetN n} (hM : M ∈ T) : CovChain T M M [M]
  | step {C B M : SetN n} {rest : List (SetN n)}
      (hC : C ∈ T) (hstep : IsCovStep T C B) (hrest : CovChain T B M rest) :
      CovChain T C M (C :: rest)

theorem build_cov_chain {n : Nat} {T : List (SetN n)}
    (hcov : ∀ C ∈ T, (∃ B ∈ T, ssub B C) → ∃ B ∈ T, IsCovStep T C B)
    {C : SetN n} (hC : C ∈ T) :
    ∃ M ∈ T, (∀ Y ∈ T, ¬ ssub Y M) ∧ ∃ ch, CovChain T C M ch := by
  suffices h : ∀ k : Nat, ∀ A ∈ T, sCard A ≤ k →
      ∃ M ∈ T, (∀ Y ∈ T, ¬ ssub Y M) ∧ ∃ ch, CovChain T A M ch by
    exact h (sCard C) C hC (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro A hA hle
    exact ⟨A, hA, fun Y _ hs => by have := sCard_lt_of_ssub hs; omega, [A], CovChain.single hA⟩
  | succ k ih =>
    intro A hA hle
    by_cases hmin : ∀ Y ∈ T, ¬ ssub Y A
    · exact ⟨A, hA, hmin, [A], CovChain.single hA⟩
    · have hex : ∃ B ∈ T, ssub B A := by
        by_cases hh : ∃ B ∈ T, ssub B A
        · exact hh
        · exfalso; apply hmin; intro Y hY hs; exact hh ⟨Y, hY, hs⟩
      obtain ⟨B, hB, hstep⟩ := hcov A hA hex
      have hlt := sCard_lt_of_ssub hstep.1
      obtain ⟨M, hM, hMmin, rest, hrest⟩ := ih B hB (by omega)
      exact ⟨M, hM, hMmin, A :: rest, CovChain.step hA hstep hrest⟩

-- ============================================================================
-- Section 4: Unified Rooted-Tree Exact Count (tree_exact_count)
-- ============================================================================

-- Gap record along a CovChain T root M ch:
-- For each r with root r = true and M r = false, there is a unique step (C, B)
-- with C r = true, B r = false, and a refined witness Z_r in T with diffSingle Z_r B r.
-- `lv r` is the 0-based index of the step (0 = top step from root).
-- `big r` is true iff |C \ B| >= 2, in which case Z_r is minimal in T!
structure GapRec {n : Nat} (T : List (SetN n)) (root M : SetN n) where
  stepTop : Fin n → SetN n
  stepBot : Fin n → SetN n
  lv : Fin n → Nat
  wit : Fin n → SetN n
  isBig : Fin n → Bool
  stepTop_mem : ∀ r, root r = true → M r = false → stepTop r ∈ T
  stepBot_mem : ∀ r, root r = true → M r = false → stepBot r ∈ T
  step_ssub : ∀ r, root r = true → M r = false → ssub (stepBot r) (stepTop r)
  step_sub_root : ∀ r, root r = true → M r = false → sub (stepTop r) root
  M_sub_stepBot : ∀ r, root r = true → M r = false → sub M (stepBot r)
  step_mem_gap : ∀ r, root r = true → M r = false → stepTop r r = true ∧ stepBot r r = false
  step_cov : ∀ r, root r = true → M r = false →
    ∀ D ∈ T, sub (stepBot r) D → sub D (stepTop r) → D = stepBot r ∨ D = stepTop r
  lv_eq_iff : ∀ r1 r2, root r1 = true → M r1 = false → root r2 = true → M r2 = false →
    lv r1 = lv r2 → stepTop r1 = stepTop r2 ∧ stepBot r1 = stepBot r2
  lv_lt_sub : ∀ r1 r2, root r1 = true → M r1 = false → root r2 = true → M r2 = false →
    lv r1 < lv r2 → sub (stepTop r2) (stepBot r1)
  wit_mem : ∀ r, root r = true → M r = false → wit r ∈ T
  wit_diff : ∀ r, root r = true → M r = false → diffSingle (wit r) (stepBot r) r
  wit_sub_top : ∀ r, root r = true → M r = false → sub (wit r) (stepTop r)
  isBig_true_spec : ∀ r, root r = true → M r = false → isBig r = true →
    (∃ r2, stepTop r r2 = true ∧ stepBot r r2 = false ∧ r2 ≠ r) ∧
    (∀ X ∈ T, ¬ ssub X (wit r)) ∧
    ssub (wit r) (stepTop r)
  isBig_false_spec : ∀ r, root r = true → M r = false → isBig r = false →
    wit r = stepTop r ∧
    ∀ k : Fin n, stepTop r k = true → stepBot r k = false → k = r
  -- For any step r with isBig r = true, stepTop r is not equal to any wit r2 and not M.
  -- (Derived below!)

-- Helper: build GapRec from a CovChain (plus the tree property to refine witnesses to minimal!).
theorem gapRec_of_covChain {n : Nat} {T : List (SetN n)} {root M : SetN n} {ch : List (SetN n)}
    (htree : ∀ X ∈ T, ∀ Y ∈ T, ∀ Z ∈ T, sub X Y → sub X Z → comp Y Z)
    (hch : CovChain T root M ch) :
    Nonempty (GapRec T root M) := by
  induction hch with
  | @single M hM =>
    refine ⟨{
      stepTop := fun _ => M
      stepBot := fun _ => M
      lv := fun _ => 0
      wit := fun _ => M
      isBig := fun _ => false
      stepTop_mem := fun _ h1 h2 => by rw [h1] at h2; cases h2
      stepBot_mem := fun _ h1 h2 => by rw [h1] at h2; cases h2
      step_ssub := fun _ h1 h2 => by rw [h1] at h2; cases h2
      step_sub_root := fun _ h1 h2 => by rw [h1] at h2; cases h2
      M_sub_stepBot := fun _ h1 h2 => by rw [h1] at h2; cases h2
      step_mem_gap := fun _ h1 h2 => by rw [h1] at h2; cases h2
      step_cov := fun _ h1 h2 => by rw [h1] at h2; cases h2
      lv_eq_iff := fun _ _ h1 h2 => by rw [h1] at h2; cases h2
      lv_lt_sub := fun _ _ h1 h2 => by rw [h1] at h2; cases h2
      wit_mem := fun _ h1 h2 => by rw [h1] at h2; cases h2
      wit_diff := fun _ h1 h2 => by rw [h1] at h2; cases h2
      wit_sub_top := fun _ h1 h2 => by rw [h1] at h2; cases h2
      isBig_true_spec := fun _ h1 h2 => by rw [h1] at h2; cases h2
      isBig_false_spec := fun _ h1 h2 => by rw [h1] at h2; cases h2
    }⟩
  | @step C B M rest hC hstep hrest ih =>
    obtain ⟨G⟩ := ih
    have hM_sub_B : sub M B := by
      clear G hC hstep
      induction hrest with
      | single _ => exact sub_refl _
      | step _ hs _ ih2 => exact sub_trans ih2 hs.1.1
    have hB_mem : B ∈ T := by
      cases hrest with
      | single h => exact h
      | step h _ _ => exact h
    -- For each r with C r = true and B r = false, refine witness!
    have href : ∀ r : Fin n, C r = true → B r = false →
        ∃ (Z : SetN n) (b : Bool),
          Z ∈ T ∧ diffSingle Z B r ∧ sub Z C ∧
          (b = true → (∃ r2, C r2 = true ∧ B r2 = false ∧ r2 ≠ r) ∧
            (∀ X ∈ T, ¬ ssub X Z) ∧ ssub Z C) ∧
          (b = false → Z = C ∧ ∀ k : Fin n, C k = true → B k = false → k = r) := by
      intro r hCr hBr
      cases gap_eq_single_or_two hstep.1.1 hBr hCr with
      | inl heq =>
        refine ⟨C, false, hC, ⟨hCr, hBr, fun k hCk hne => ?_⟩, sub_refl C,
          (fun h => nomatch h),
          (fun _ => ⟨rfl, fun k hCk hBk => ?_⟩)⟩
        · have := congrFun heq k; simp [sInsert, hne] at this; rw [hCk] at this; exact this.symm
        · have := congrFun heq k; by_cases hkr : k = r
          · exact hkr
          · simp [sInsert, hkr, hBk] at this; rw [hCk] at this; cases this
      | inr h2 =>
        obtain ⟨Z0, hZ0T, hZ0d⟩ := hstep.2.2 r hCr hBr
        have hZ0_sub_C : sub Z0 C := by
          intro k hk
          by_cases hkr : k = r
          · rw [hkr]; exact hCr
          · exact hstep.1.1 k (hZ0d.2.2 k hk hkr)
        have hZ0_ss_C : ssub Z0 C := by
          obtain ⟨r2, hBr2, hCr2, hr2ne⟩ := h2
          refine ⟨hZ0_sub_C, fun heq => ?_⟩
          have hZ0r2 : Z0 r2 = true := heq ▸ hCr2
          have hBr2' := hZ0d.2.2 r2 hZ0r2 hr2ne
          rw [hBr2] at hBr2'; cases hBr2'
        have hnot_B_sub_Z0 : ¬ sub B Z0 := by
          intro hBZ
          cases hstep.2.1 Z0 hZ0T hBZ hZ0_sub_C with
          | inl e => have := hZ0d.1; rw [e, hBr] at this; cases this
          | inr e => exact hZ0_ss_C.2 e
        obtain ⟨Mr, hMrT, hMr_sub_Z0, hMr_min⟩ := exists_minimal_below hZ0T
        have hnot_Mr_sub_B : ¬ sub Mr B := by
          intro hMB
          cases htree Mr hMrT Z0 hZ0T B hB_mem hMr_sub_Z0 hMB with
          | inl hZB =>
            have := hZ0d.1; have := hZB r this; rw [hBr] at this; cases this
          | inr hBZ => exact hnot_B_sub_Z0 hBZ
        have hMr_diff : diffSingle Mr B r := by
          refine ⟨?_, hBr, fun k hMk hne => hZ0d.2.2 k (hMr_sub_Z0 k hMk) hne⟩
          cases hMrr : Mr r
          · exfalso; apply hnot_Mr_sub_B; intro k hk
            by_cases hkr : k = r
            · rw [hkr, hMrr] at hk; cases hk
            · exact hZ0d.2.2 k (hMr_sub_Z0 k hk) hkr
          · rfl
        have hMr_ss_C : ssub Mr C := ssub_of_sub_of_ssub hMr_sub_Z0 hZ0_ss_C
        obtain ⟨r2, hBr2, hCr2, hr2ne⟩ := h2
        exact ⟨Mr, true, hMrT, hMr_diff, hMr_ss_C.1,
          fun _ => ⟨⟨r2, hCr2, hBr2, hr2ne⟩, hMr_min, hMr_ss_C⟩,
          fun h => by cases h⟩
    letI : DecidablePred (fun r : Fin n => C r = true ∧ B r = false) := inferInstance
    let wFn : Fin n → SetN n := fun r =>
      if h : C r = true ∧ B r = false then Classical.choose (href r h.1 h.2) else G.wit r
    let bFn : Fin n → Bool := fun r =>
      if h : C r = true ∧ B r = false then Classical.choose (Classical.choose_spec (href r h.1 h.2)) else G.isBig r
    have hspec : ∀ r (h : C r = true ∧ B r = false),
        wFn r ∈ T ∧ diffSingle (wFn r) B r ∧ sub (wFn r) C ∧
        (bFn r = true → (∃ r2, C r2 = true ∧ B r2 = false ∧ r2 ≠ r) ∧
          (∀ X ∈ T, ¬ ssub X (wFn r)) ∧ ssub (wFn r) C) ∧
        (bFn r = false → wFn r = C ∧ ∀ k : Fin n, C k = true → B k = false → k = r) := by
      intro r h
      simp only [wFn, bFn, dite_eq_left h]
      exact Classical.choose_spec (Classical.choose_spec (href r h.1 h.2))
    refine ⟨{
      stepTop := fun r => if B r = false then C else G.stepTop r,
      stepBot := fun r => if B r = false then B else G.stepBot r,
      lv := fun r => if B r = false then 0 else G.lv r + 1,
      wit := wFn,
      isBig := bFn,
      stepTop_mem := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact hC
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact G.stepTop_mem r hBt hMr,
      stepBot_mem := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact hB_mem
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact G.stepBot_mem r hBt hMr,
      step_ssub := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact hstep.1
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact G.step_ssub r hBt hMr,
      step_sub_root := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact sub_refl C
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact sub_trans (G.step_sub_root r hBt hMr) hstep.1.1,
      M_sub_stepBot := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact hM_sub_B
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact G.M_sub_stepBot r hBt hMr,
      step_mem_gap := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact hCr
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr]; exact G.step_mem_gap r hBt hMr,
      step_cov := fun r hCr hMr D hD h1 h2 => by
        by_cases hBr : B r = false
        · simp [hBr] at h1 h2 ⊢; exact hstep.2.1 D hD h1 h2
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          simp [hBr] at h1 h2 ⊢; exact G.step_cov r hBt hMr D hD h1 h2,
      lv_eq_iff := fun r1 r2 hC1 hM1 hC2 hM2 hlv => by
        by_cases hB1 : B r1 = false <;> by_cases hB2 : B r2 = false
        · simp [hB1, hB2]
        · simp [hB1, hB2] at hlv
        · simp [hB1, hB2] at hlv
        · have hBt1 : B r1 = true := by cases hv : B r1 <;> simp_all
          have hBt2 : B r2 = true := by cases hv : B r2 <;> simp_all
          simp [hB1, hB2] at hlv ⊢
          exact G.lv_eq_iff r1 r2 hBt1 hM1 hBt2 hM2 (by omega),
      lv_lt_sub := fun r1 r2 hC1 hM1 hC2 hM2 hlt => by
        by_cases hB1 : B r1 = false <;> by_cases hB2 : B r2 = false
        · simp [hB1, hB2] at hlt
        · have hBt2 : B r2 = true := by cases hv : B r2 <;> simp_all
          simp [hB1, hB2]; exact G.step_sub_root r2 hBt2 hM2
        · simp [hB1, hB2] at hlt
        · have hBt1 : B r1 = true := by cases hv : B r1 <;> simp_all
          have hBt2 : B r2 = true := by cases hv : B r2 <;> simp_all
          simp [hB1, hB2] at hlt ⊢
          exact G.lv_lt_sub r1 r2 hBt1 hM1 hBt2 hM2 (by omega),
      wit_mem := fun r hCr hMr => by
        by_cases hBr : B r = false
        · exact (hspec r ⟨hCr, hBr⟩).1
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          have hnot : ¬ (C r = true ∧ B r = false) := fun ⟨_, hf⟩ => hBr hf
          simp only [wFn, dite_eq_right hnot]; exact G.wit_mem r hBt hMr,
      wit_diff := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact (hspec r ⟨hCr, hBr⟩).2.1
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          have hnot : ¬ (C r = true ∧ B r = false) := fun ⟨_, hf⟩ => hBr hf
          simp only [wFn, dite_eq_right hnot, ite_eq_right hBr]; exact G.wit_diff r hBt hMr,
      wit_sub_top := fun r hCr hMr => by
        by_cases hBr : B r = false
        · simp [hBr]; exact (hspec r ⟨hCr, hBr⟩).2.2.1
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          have hnot : ¬ (C r = true ∧ B r = false) := fun ⟨_, hf⟩ => hBr hf
          simp only [wFn, dite_eq_right hnot, ite_eq_right hBr]; exact G.wit_sub_top r hBt hMr,
      isBig_true_spec := fun r hCr hMr hb => by
        by_cases hBr : B r = false
        · simp [hBr]; exact (hspec r ⟨hCr, hBr⟩).2.2.2.1 hb
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          have hnot : ¬ (C r = true ∧ B r = false) := fun ⟨_, hf⟩ => hBr hf
          simp only [wFn, bFn, dite_eq_right hnot, ite_eq_right hBr] at hb ⊢
          exact G.isBig_true_spec r hBt hMr hb,
      isBig_false_spec := fun r hCr hMr hb => by
        by_cases hBr : B r = false
        · simp [hBr]; exact (hspec r ⟨hCr, hBr⟩).2.2.2.2 hb
        · have hBt : B r = true := by cases hv : B r <;> simp_all
          have hnot : ¬ (C r = true ∧ B r = false) := fun ⟨_, hf⟩ => hBr hf
          simp only [wFn, bFn, dite_eq_right hnot, ite_eq_right hBr] at hb ⊢
          exact G.isBig_false_spec r hBt hMr hb
    }⟩

theorem gapRec_wit_inj {n : Nat} {T : List (SetN n)} {root M : SetN n}
    (G : GapRec T root M) {r1 r2 : Fin n}
    (hr1 : root r1 = true) (hm1 : M r1 = false)
    (hr2 : root r2 = true) (hm2 : M r2 = false)
    (heq : G.wit r1 = G.wit r2) : r1 = r2 := by
  rcases Nat.lt_trichotomy (G.lv r1) (G.lv r2) with hlt | hlv | hgt
  · exfalso
    have hsub := G.lv_lt_sub r1 r2 hr1 hm1 hr2 hm2 hlt
    have h1 := (G.wit_diff r1 hr1 hm1).1
    have h2 := (G.wit_diff r1 hr1 hm1).2.1
    have h3 : G.wit r1 r1 = true := h1
    rw [heq] at h3
    have h4 := hsub r1 (G.wit_sub_top r2 hr2 hm2 r1 h3)
    rw [h2] at h4; cases h4
  · have ⟨_, hbot⟩ := G.lv_eq_iff r1 r2 hr1 hm1 hr2 hm2 hlv
    have d1 := G.wit_diff r1 hr1 hm1
    have d2 := G.wit_diff r2 hr2 hm2
    rw [heq, hbot] at d1
    exact diffSingle_inj d1 d2
  · exfalso
    have hsub := G.lv_lt_sub r2 r1 hr2 hm2 hr1 hm1 hgt
    have h1 := (G.wit_diff r2 hr2 hm2).1
    have h2 := (G.wit_diff r2 hr2 hm2).2.1
    have h3 : G.wit r2 r2 = true := h1
    rw [← heq] at h3
    have h4 := hsub r2 (G.wit_sub_top r1 hr1 hm1 r2 h3)
    rw [h2] at h4; cases h4

theorem gapRec_wit_ne_M {n : Nat} {T : List (SetN n)} {root M : SetN n}
    (G : GapRec T root M) {r : Fin n} (hr : root r = true) (hm : M r = false) :
    G.wit r ≠ M := by
  intro heq
  have h1 := (G.wit_diff r hr hm).1
  rw [heq, hm] at h1; cases h1

theorem gapRec_stepTop_not_wit {n : Nat} {T : List (SetN n)} {root M : SetN n}
    (G : GapRec T root M) {r1 r2 : Fin n}
    (hr1 : root r1 = true) (hm1 : M r1 = false) (hb1 : G.isBig r1 = true)
    (hr2 : root r2 = true) (hm2 : M r2 = false) :
    G.stepTop r1 ≠ G.wit r2 := by
  intro heq
  rcases Nat.lt_trichotomy (G.lv r1) (G.lv r2) with hlt | hlv | hgt
  · have hsub := G.lv_lt_sub r1 r2 hr1 hm1 hr2 hm2 hlt
    have h1 := (G.step_mem_gap r1 hr1 hm1).1
    have h2 := (G.step_mem_gap r1 hr1 hm1).2
    rw [heq] at h1
    have h3 := hsub r1 (G.wit_sub_top r2 hr2 hm2 r1 h1)
    rw [h2] at h3; cases h3
  · have ⟨htop, hbot⟩ := G.lv_eq_iff r1 r2 hr1 hm1 hr2 hm2 hlv
    have hspec1 := G.isBig_true_spec r1 hr1 hm1 hb1
    cases hb2 : G.isBig r2 with
    | false =>
      have ⟨_, huniq⟩ := G.isBig_false_spec r2 hr2 hm2 hb2
      obtain ⟨r3, h3t, h3b, h3ne⟩ := hspec1.1
      rw [htop] at h3t; rw [hbot] at h3b
      have hr3 := huniq r3 h3t h3b
      have hr1' := huniq r1 (htop ▸ (G.step_mem_gap r1 hr1 hm1).1) (hbot ▸ (G.step_mem_gap r1 hr1 hm1).2)
      exact h3ne (hr3.trans hr1'.symm)
    | true =>
      have hss := (G.isBig_true_spec r2 hr2 hm2 hb2).2.2
      rw [← htop, ← heq] at hss
      exact hss.2 rfl
  · have hsub := G.lv_lt_sub r2 r1 hr2 hm2 hr1 hm1 hgt
    have h1 := (G.wit_diff r2 hr2 hm2).1
    have h2 := (G.wit_diff r2 hr2 hm2).2.1
    have h3 : G.stepTop r1 r2 = true := heq ▸ h1
    have h4 := hsub r2 h3
    rw [h2] at h4; cases h4

theorem gapRec_stepTop_ne_M {n : Nat} {T : List (SetN n)} {root M : SetN n}
    (G : GapRec T root M) {r : Fin n} (hr : root r = true) (hm : M r = false) :
    G.stepTop r ≠ M := by
  intro heq
  have h1 := (G.step_mem_gap r hr hm).1
  rw [heq, hm] at h1; cases h1

-- Key slot-counting lemma: if L is a Nodup list of elements whose images under W
-- are pairwise incomparable, all outside T, and lie in OutSlots (each absorbing at most
-- one element via diffSingle U (W x) x), then L.length <= Ein.length + OutSlots.length!
theorem count_witnesses_in_Ein_Out {n : Nat}
    {Ein : List (SetN n)} {OutSlots : List (List (SetN n))}
    {U : SetN n} {xs : List (Fin n)} (hxs_nd : xs.Nodup)
    (W : Fin n → SetN n)
    (hW_diff : ∀ x ∈ xs, diffSingle U (W x) x)
    (hW_loc : ∀ x ∈ xs, W x ∈ Ein ∨ ∃ S ∈ OutSlots, W x ∈ S)
    (hOut_one : ∀ S ∈ OutSlots, ∀ W1 ∈ S, ∀ W2 ∈ S, ∀ x1 x2 : Fin n,
      diffSingle U W1 x1 → diffSingle U W2 x2 → x1 = x2) :
    xs.length ≤ Ein.length + OutSlots.length := by
  let inEin := xs.filter (fun x => decide (W x ∈ Ein))
  let inOut := xs.filter (fun x => Bool.not (decide (W x ∈ Ein)))
  have hpart : inEin.length + inOut.length = xs.length := by
    have h : ∀ l : List (Fin n),
        l.countP (fun x => decide (W x ∈ Ein)) +
        l.countP (fun x => Bool.not (decide (W x ∈ Ein))) = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons, List.length_cons]
        cases decide (W a ∈ Ein) <;> simp <;> omega
    have hp := h xs
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hp
    exact hp
  have h1 : inEin.length ≤ Ein.length := by
    apply length_map_le_of_sub W (nodup_filter_ok _ hxs_nd)
    · intro x hx y hy heq
      have hx' := (List.mem_filter.mp hx).1
      have hy' := (List.mem_filter.mp hy).1
      exact diffSingle_inj (hW_diff x hx') (heq ▸ hW_diff y hy')
    · intro x hx
      have hd := (List.mem_filter.mp hx).2
      exact of_decide_eq_true hd
  have h2 : inOut.length ≤ OutSlots.length := by
    have hexS : ∀ x ∈ inOut, ∃ S ∈ OutSlots, W x ∈ S := by
      intro x hx
      have hx' := (List.mem_filter.mp hx).1
      have hnot : W x ∉ Ein := by
        intro hm
        have hd := (List.mem_filter.mp hx).2
        simp [hm] at hd
      exact (hW_loc x hx').resolve_left hnot
    letI : DecidablePred (fun S : List (SetN n) => S ∈ OutSlots) := inferInstance
    let slotOf : Fin n → List (SetN n) := fun x =>
      if h : ∃ S ∈ OutSlots, W x ∈ S then Classical.choose h else []
    have hslot_spec : ∀ x ∈ inOut, slotOf x ∈ OutSlots ∧ W x ∈ slotOf x := by
      intro x hx
      simp only [slotOf, dite_eq_left (hexS x hx)]
      exact Classical.choose_spec (hexS x hx)
    apply length_map_le_of_sub slotOf (nodup_filter_ok _ hxs_nd)
    · intro x hx y hy heq
      have sx := hslot_spec x hx
      have sy := hslot_spec y hy
      rw [← heq] at sy
      exact hOut_one (slotOf x) sx.1 (W x) sx.2 (W y) sy.2 x y
        (hW_diff x (List.mem_filter.mp hx).1)
        (hW_diff y (List.mem_filter.mp hy).1)
    · intro x hx
      exact (hslot_spec x hx).1
  omega

-- Main unified theorem: |T| + |OutSlots| >= |root| + 1
theorem tree_exact_count {n : Nat}
    (T : List (SetN n)) (hTnd : T.Nodup)
    (root : SetN n) (hroot : root ∈ T)
    (hnonempty : ∀ X ∈ T, X ≠ sEmpty n)
    (hsub_root : ∀ X ∈ T, sub X root)
    (htree : ∀ X ∈ T, ∀ Y ∈ T, ∀ Z ∈ T, sub X Y → sub X Z → comp Y Z)
    (hcov : ∀ C ∈ T, (∃ B ∈ T, ssub B C) → ∃ B ∈ T, IsCovStep T C B)
    (OutSlots : List (List (SetN n)))
    (hOut_at_most_one : ∀ U ∈ T, (∀ X ∈ T, ¬ ssub X U) →
      ∀ S ∈ OutSlots, ∀ W1 ∈ S, ∀ W2 ∈ S, ∀ x1 x2 : Fin n,
        diffSingle U W1 x1 → diffSingle U W2 x2 → x1 = x2)
    (hmin_wit : ∀ U ∈ T, (∀ X ∈ T, ¬ ssub X U) →
      ∀ x : Fin n, U x = true →
        (∃ W ∈ T, diffSingle U W x) ∨
        (∃ S ∈ OutSlots, ∃ W ∈ S, diffSingle U W x))
    (h_one_case : ∀ M ∈ T, (∀ X ∈ T, ¬ ssub X M) → sCard M = 1 →
      1 ≤ OutSlots.length ∨ (∃ X ∈ T, ∃ Y ∈ T, inc X Y)) :
    sCard root + 1 ≤ T.length + OutSlots.length := by
  obtain ⟨M, hM, hMmin, ch, hch⟩ := build_cov_chain hcov hroot
  obtain ⟨G⟩ := gapRec_of_covChain htree hch
  have hM_sub_root : sub M root := hsub_root M hM
  let gapList := (List.finRange n).filter (fun r => root r && Bool.not (M r))
  have hgap_nd : gapList.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
  have hgap_len : gapList.length + sCard M = sCard root := diffList_length hM_sub_root
  have hgap_mem : ∀ r ∈ gapList, root r = true ∧ M r = false := by
    intro r hr
    have hd := (List.mem_filter.mp hr).2
    cases h1 : root r <;> cases h2 : M r <;> simp_all
  let witList := gapList.map G.wit
  have hwit_nd : witList.Nodup := by
    suffices h : ∀ l : List (Fin n), l.Nodup → (∀ r ∈ l, root r = true ∧ M r = false) →
        (l.map G.wit).Nodup from h gapList hgap_nd hgap_mem
    intro l hl hmem; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun r hr => hmem r (List.mem_cons_of_mem a hr))⟩
      intro hm
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      have hx' := hmem x (List.mem_cons_of_mem a hx)
      have ha' := hmem a (List.mem_cons_self ..)
      exact han (gapRec_wit_inj G hx'.1 hx'.2 ha'.1 ha'.2 heq ▸ hx)
  let base := M :: witList
  have hbase_nd : base.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hwit_nd⟩
    intro hm
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
    have hr' := hgap_mem r hr
    exact gapRec_wit_ne_M G hr'.1 hr'.2 heq
  have hbase_sub : ∀ X ∈ base, X ∈ T := by
    intro X hX
    cases List.mem_cons.mp hX with
    | inl e => exact e ▸ hM
    | inr hm =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      have hr' := hgap_mem r hr
      exact G.wit_mem r hr'.1 hr'.2
  let Ein := T.filter (fun X => decide (X ∉ base))
  have hT_decomp : Ein.length + base.length = T.length := by
    have hp : ∀ xs : List (SetN n),
        xs.countP (fun X => decide (X ∉ base)) +
        xs.countP (fun X => decide (X ∈ base)) = xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons, List.length_cons]
        have hnot : (fun X => decide (X ∉ base)) = (fun X => Bool.not (decide (X ∈ base))) := by
          funext X; by_cases hX : X ∈ base <;> simp [hX]
        rw [hnot] at ih ⊢
        by_cases ha : a ∈ base <;> simp [ha] <;> omega
    have h1 := hp T
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h1
    have h2 : (T.filter (fun X => decide (X ∈ base))).length = base.length := by
      apply Nat.le_antisymm
      · apply length_le_of_subset_nodup (nodup_filter_ok _ hTnd)
        intro X hX; exact of_decide_eq_true (List.mem_filter.mp hX).2
      · apply length_le_of_subset_nodup hbase_nd
        intro X hX; exact List.mem_filter.mpr ⟨hbase_sub X hX, decide_eq_true hX⟩
    rw [h2] at h1; exact h1
  have hbase_len : base.length = gapList.length + 1 := by
    simp [base, witList, List.length_map]
  suffices hgoal : sCard M ≤ Ein.length + OutSlots.length by omega
  have hM_pos : 0 < sCard M := by
    by_cases hz : sCard M = 0
    · exact False.elim (hnonempty M hM (sCard_eq_zero_iff.mp hz))
    · omega
  by_cases hM1 : sCard M = 1
  · cases h_one_case M hM hMmin hM1 with
    | inl ho => omega
    | inr hinc_ex =>
      suffices hEin_pos : 1 ≤ Ein.length by omega
      by_cases hbig_ex : ∃ r ∈ gapList, G.isBig r = true
      · obtain ⟨r, hr, hb⟩ := hbig_ex
        have hr' := hgap_mem r hr
        have htop_in_Ein : G.stepTop r ∈ Ein := by
          refine List.mem_filter.mpr ⟨G.stepTop_mem r hr'.1 hr'.2, decide_eq_true ?_⟩
          intro hmb
          cases List.mem_cons.mp hmb with
          | inl e => exact gapRec_stepTop_ne_M G hr'.1 hr'.2 e
          | inr hm =>
            obtain ⟨r2, hr2, heq⟩ := List.mem_map.mp hm
            have hr2' := hgap_mem r2 hr2
            exact gapRec_stepTop_not_wit G hr'.1 hr'.2 hb hr2'.1 hr2'.2 heq.symm
        have := List.length_pos_of_mem htop_in_Ein; omega
      · -- All gaps have isBig = false, so base is a chain!
        by_cases hz : Ein.length = 0
        · exfalso
          obtain ⟨X, hXT, Y, hYT, hXY⟩ := hinc_ex
          have hmem_base : ∀ Z ∈ T, Z ∈ base := by
            intro Z hZ
            by_cases hzb : Z ∈ base
            · exact hzb
            · exfalso
              have hm : Z ∈ Ein := List.mem_filter.mpr ⟨hZ, decide_eq_true hzb⟩
              have := List.length_pos_of_mem hm; omega
          have hbase_chain : ∀ A ∈ base, ∀ B ∈ base, comp A B := by
            have hall_false : ∀ r ∈ gapList, G.isBig r = false := by
              intro r hr
              cases h : G.isBig r
              · rfl
              · exact False.elim (hbig_ex ⟨r, hr, h⟩)
            have hM_sub_wit : ∀ r ∈ gapList, sub M (G.wit r) := by
              intro r hr
              have hr' := hgap_mem r hr
              have ⟨hw, _⟩ := G.isBig_false_spec r hr'.1 hr'.2 (hall_false r hr)
              rw [hw]
              exact sub_trans (G.M_sub_stepBot r hr'.1 hr'.2) (G.step_ssub r hr'.1 hr'.2).1
            have hwit_comp : ∀ r1 ∈ gapList, ∀ r2 ∈ gapList, comp (G.wit r1) (G.wit r2) := by
              intro r1 hr1 r2 hr2
              have h1' := hgap_mem r1 hr1
              have h2' := hgap_mem r2 hr2
              have ⟨hw1, _⟩ := G.isBig_false_spec r1 h1'.1 h1'.2 (hall_false r1 hr1)
              have ⟨hw2, _⟩ := G.isBig_false_spec r2 h2'.1 h2'.2 (hall_false r2 hr2)
              rcases Nat.lt_trichotomy (G.lv r1) (G.lv r2) with hlt | hlv | hgt
              · right; rw [hw2]
                exact sub_trans (G.lv_lt_sub r1 r2 h1'.1 h1'.2 h2'.1 h2'.2 hlt)
                  (hw1 ▸ (G.step_ssub r1 h1'.1 h1'.2).1)
              · left; rw [hw1, hw2, (G.lv_eq_iff r1 r2 h1'.1 h1'.2 h2'.1 h2'.2 hlv).1]
                exact sub_refl _
              · left; rw [hw1]
                exact sub_trans (G.lv_lt_sub r2 r1 h2'.1 h2'.2 h1'.1 h1'.2 hgt)
                  (hw2 ▸ (G.step_ssub r2 h2'.1 h2'.2).1)
            intro A hA B hB
            cases List.mem_cons.mp hA with
            | inl eA =>
              subst eA
              cases List.mem_cons.mp hB with
              | inl eB => subst eB; exact comp_refl _
              | inr hmB =>
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmB
                exact Or.inl (hM_sub_wit r hr)
            | inr hmA =>
              obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hmA
              cases List.mem_cons.mp hB with
              | inl eB => subst eB; exact Or.inr (hM_sub_wit r1 hr1)
              | inr hmB =>
                obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hmB
                exact hwit_comp r1 hr1 r2 hr2
          cases hbase_chain X (hmem_base X hXT) Y (hmem_base Y hYT) with
          | inl h => exact hXY.1 h
          | inr h => exact hXY.2 h
        · omega
  · -- sCard M >= 2!
    let Mlist := (List.finRange n).filter (fun j => M j)
    have hMlist_nd : Mlist.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
    have hMlist_len : Mlist.length = sCard M := memList_length_eq_sCard M
    have hMlist_mem : ∀ j ∈ Mlist, M j = true := fun j hj => (List.mem_filter.mp hj).2
    have hQ_ex : ∀ j ∈ Mlist, ∃ W, diffSingle M W j ∧ (W ∈ T ∨ ∃ S ∈ OutSlots, W ∈ S) := by
      intro j hj
      rcases hmin_wit M hM hMmin j (hMlist_mem j hj) with ⟨W, hWT, hd⟩ | ⟨S, hS, W, hWS, hd⟩
      · exact ⟨W, hd, Or.inl hWT⟩
      · exact ⟨W, hd, Or.inr ⟨S, hS, hWS⟩⟩
    let Qfn : Fin n → SetN n := fun j =>
      if h : j ∈ Mlist then Classical.choose (hQ_ex j h) else M
    have hQ_spec : ∀ j ∈ Mlist, diffSingle M (Qfn j) j ∧ (Qfn j ∈ T ∨ ∃ S ∈ OutSlots, Qfn j ∈ S) := by
      intro j hj; simp only [Qfn, dite_eq_left hj]; exact Classical.choose_spec (hQ_ex j hj)
    by_cases hhit : ∃ j ∈ Mlist, ∃ r ∈ gapList, G.isBig r = true ∧ Qfn j = G.wit r
    · obtain ⟨j0, hj0, r0, hr0, hb0, heq0⟩ := hhit
      have hcard_r0 : sCard M ≤ sCard (G.wit r0) := by
        have hr0' := hgap_mem r0 hr0
        have hd := (hQ_spec j0 hj0).1
        have h1 : sub (sErase M j0) (G.wit r0) := by
          intro k hk
          by_cases hkj : k = j0
          · simp [sErase, hkj] at hk
          · simp [sErase, hkj] at hk; rw [← heq0]; exact hd.2.2 k hk hkj
        have h2 : sErase M j0 r0 = false := by
          by_cases h : r0 = j0
          · simp [sErase, h]
          · simp [sErase, h, hr0'.2]
        have h3 : G.wit r0 r0 = true := (G.wit_diff r0 hr0'.1 hr0'.2).1
        have hlt := countP_lt (fun k _ hk => h1 k hk) (List.mem_finRange r0) h2 h3
        change sCard (sErase M j0) < sCard (G.wit r0) at hlt
        have hce := sCard_erase (hMlist_mem j0 hj0)
        omega
      let bigCand := gapList.filter (fun r => G.isBig r && decide (sCard M ≤ sCard (G.wit r)))
      have hr0_bc : r0 ∈ bigCand :=
        List.mem_filter.mpr ⟨hr0, by simp [hb0, hcard_r0]⟩
      have hmin_lv : ∀ l : List (Fin n), l ≠ [] → ∃ rs ∈ l, ∀ r ∈ l, G.lv rs ≤ G.lv r := by
        intro l; induction l with
        | nil => intro h; exact False.elim (h rfl)
        | cons a as ih =>
          intro _
          cases as with
          | nil => exact ⟨a, List.mem_cons_self .., fun r hr => by
              cases List.mem_cons.mp hr with | inl e => subst e; exact Nat.le_refl _ | inr h => cases h⟩
          | cons b bs =>
            obtain ⟨rs, hrs, hle⟩ := ih (List.cons_ne_nil b bs)
            by_cases h : G.lv a ≤ G.lv rs
            · refine ⟨a, List.mem_cons_self .., fun r hr => ?_⟩
              cases List.mem_cons.mp hr with
              | inl e => subst e; exact Nat.le_refl _
              | inr hm => exact Nat.le_trans h (hle r hm)
            · refine ⟨rs, List.mem_cons_of_mem a hrs, fun r hr => ?_⟩
              cases List.mem_cons.mp hr with
              | inl e => subst e; omega
              | inr hm => exact hle r hm
      have hbc_ne : bigCand ≠ [] := fun e => by rw [e] at hr0_bc; cases hr0_bc
      obtain ⟨rs, hrs_bc, hrs_min⟩ := hmin_lv bigCand hbc_ne
      have hrs_gap : rs ∈ gapList := (List.mem_filter.mp hrs_bc).1
      have hrs_prop := (List.mem_filter.mp hrs_bc).2
      have hrs_big : G.isBig rs = true := by cases h1 : G.isBig rs <;> simp_all
      have hrs_card : sCard M ≤ sCard (G.wit rs) := by
        have h2 : decide (sCard M ≤ sCard (G.wit rs)) = true := by
          cases h1 : G.isBig rs <;> simp_all
        exact of_decide_eq_true h2
      have hrs' := hgap_mem rs hrs_gap
      let U := G.wit rs
      have hU_mem : U ∈ T := G.wit_mem rs hrs'.1 hrs'.2
      have hU_min : ∀ X ∈ T, ¬ ssub X U := (G.isBig_true_spec rs hrs'.1 hrs'.2 hrs_big).2.1
      have hU_ss_top : ssub U (G.stepTop rs) := (G.isBig_true_spec rs hrs'.1 hrs'.2 hrs_big).2.2
      have hU_rs : U rs = true := (G.wit_diff rs hrs'.1 hrs'.2).1
      have htop_Ein : G.stepTop rs ∈ Ein := by
        refine List.mem_filter.mpr ⟨G.stepTop_mem rs hrs'.1 hrs'.2, decide_eq_true ?_⟩
        intro hmb
        cases List.mem_cons.mp hmb with
        | inl e => exact gapRec_stepTop_ne_M G hrs'.1 hrs'.2 e
        | inr hm =>
          obtain ⟨r2, hr2, heq⟩ := List.mem_map.mp hm
          have hr2' := hgap_mem r2 hr2
          exact gapRec_stepTop_not_wit G hrs'.1 hrs'.2 hrs_big hr2'.1 hr2'.2 heq.symm
      let Usub := (List.finRange n).filter (fun x => U x && decide (x ≠ rs))
      have hUsub_nd : Usub.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
      have hUsub_len : Usub.length + 1 = sCard U := by
        have heq : Usub = (List.finRange n).filter (fun x => sErase U rs x) := by
          apply List.filter_congr; intro x _
          by_cases hxr : x = rs <;> simp [sErase, hxr]
        rw [heq, memList_length_eq_sCard]; exact sCard_erase hU_rs
      have hUsub_mem : ∀ x ∈ Usub, U x = true ∧ x ≠ rs := by
        intro x hx; have hd := (List.mem_filter.mp hx).2
        by_cases h : x = rs <;> simp_all
      have hW_ex : ∀ x ∈ Usub, ∃ W, diffSingle U W x ∧ (W ∈ T ∨ ∃ S ∈ OutSlots, W ∈ S) := by
        intro x hx
        rcases hmin_wit U hU_mem hU_min x (hUsub_mem x hx).1 with ⟨W, hWT, hd⟩ | ⟨S, hS, W, hWS, hd⟩
        · exact ⟨W, hd, Or.inl hWT⟩
        · exact ⟨W, hd, Or.inr ⟨S, hS, hWS⟩⟩
      let Wfn : Fin n → SetN n := fun x =>
        if h : x ∈ Usub then Classical.choose (hW_ex x h) else U
      have hW_spec : ∀ x ∈ Usub, diffSingle U (Wfn x) x ∧ (Wfn x ∈ T ∨ ∃ S ∈ OutSlots, Wfn x ∈ S) := by
        intro x hx; simp only [Wfn, dite_eq_left hx]; exact Classical.choose_spec (hW_ex x hx)
      let Ein' := Ein.erase (G.stepTop rs)
      have hEin'_len : Ein'.length + 1 = Ein.length := length_erase_pos htop_Ein
      have hW_loc : ∀ x ∈ Usub, Wfn x ∈ Ein' ∨ ∃ S ∈ OutSlots, Wfn x ∈ S := by
        intro x hx
        have ⟨hd, hloc⟩ := hW_spec x hx
        have ⟨hUx, hxr⟩ := hUsub_mem x hx
        cases hloc with
        | inr ho => exact Or.inr ho
        | inl hWT =>
          left
          have hne_top : Wfn x ≠ G.stepTop rs := by
            intro heq
            have h1 := hd.2.1; rw [heq] at h1
            have h2 := hU_ss_top.1 x hUx
            rw [h2] at h1; cases h1
          apply List.mem_erase_of_ne hne_top |>.mpr
          refine List.mem_filter.mpr ⟨hWT, decide_eq_true ?_⟩
          intro hmb
          have hrs_W : Wfn x rs = true := hd.2.2 rs hU_rs hxr.symm
          cases List.mem_cons.mp hmb with
          | inl e =>
            rw [e] at hrs_W
            have hM_rs := G.M_sub_stepBot rs hrs'.1 hrs'.2 rs hrs_W
            have hbot_rs := (G.step_mem_gap rs hrs'.1 hrs'.2).2
            rw [hbot_rs] at hM_rs; cases hM_rs
          | inr hm =>
            obtain ⟨r2, hr2, heq⟩ := List.mem_map.mp hm
            have hr2' := hgap_mem r2 hr2
            rcases Nat.lt_trichotomy (G.lv r2) (G.lv rs) with hlt | hlv | hgt
            · cases hb2 : G.isBig r2 with
              | false =>
                have ⟨hw2, _⟩ := G.isBig_false_spec r2 hr2'.1 hr2'.2 hb2
                have hsub_step := G.lv_lt_sub r2 rs hr2'.1 hr2'.2 hrs'.1 hrs'.2 hlt
                have hU_sub_bot := sub_trans hU_ss_top.1 hsub_step
                have hx_top : G.stepTop r2 x = true := (G.step_ssub r2 hr2'.1 hr2'.2).1 x (hU_sub_bot x hUx)
                have hwx : Wfn x x = true := by rw [← heq, hw2]; exact hx_top
                rw [hd.2.1] at hwx; cases hwx
              | true =>
                have hsub_step := G.lv_lt_sub r2 rs hr2'.1 hr2'.2 hrs'.1 hrs'.2 hlt
                have hU_sub_bot := sub_trans hU_ss_top.1 hsub_step
                have h1 : sub (sErase U x) (G.wit r2) := by
                  intro k hk
                  by_cases hkx : k = x
                  · simp [sErase, hkx] at hk
                  · simp [sErase, hkx] at hk; rw [heq]; exact hd.2.2 k hk hkx
                have h2 : sErase U x r2 = false := by
                  by_cases h : r2 = x
                  · simp [sErase, h]
                  · simp [sErase, h]
                    cases hUr2 : U r2
                    · rfl
                    · have hbr2 := hU_sub_bot r2 hUr2
                      have := (G.step_mem_gap r2 hr2'.1 hr2'.2).2
                      rw [this] at hbr2; cases hbr2
                have h3 : G.wit r2 r2 = true := (G.wit_diff r2 hr2'.1 hr2'.2).1
                have hlt_c := countP_lt (fun k _ hk => h1 k hk) (List.mem_finRange r2) h2 h3
                change sCard (sErase U x) < sCard (G.wit r2) at hlt_c
                have hce := sCard_erase hUx
                have hMU : sCard M ≤ sCard U := hrs_card
                have hr2_card : sCard M ≤ sCard (G.wit r2) := by omega
                have hr2_bc : r2 ∈ bigCand :=
                  List.mem_filter.mpr ⟨hr2, by simp [hb2, hr2_card]⟩
                have := hrs_min r2 hr2_bc
                omega
            · have ⟨_, hbot⟩ := G.lv_eq_iff r2 rs hr2'.1 hr2'.2 hrs'.1 hrs'.2 hlv
              by_cases hrr : r2 = rs
              · subst hrr
                have h1 := hd.2.1; rw [← heq] at h1
                have h2 : G.wit r2 x = true := hUx
                rw [h2] at h1; cases h1
              · have hd2 := G.wit_diff r2 hr2'.1 hr2'.2
                rw [hbot] at hd2
                have hbot_rs := hd2.2.2 rs (heq ▸ hrs_W) (Ne.symm hrr)
                rw [(G.step_mem_gap rs hrs'.1 hrs'.2).2] at hbot_rs; cases hbot_rs
            · have hsub_step := G.lv_lt_sub rs r2 hrs'.1 hrs'.2 hr2'.1 hr2'.2 hgt
              have hbot_rs := hsub_step rs (G.wit_sub_top r2 hr2'.1 hr2'.2 rs (heq ▸ hrs_W))
              rw [(G.step_mem_gap rs hrs'.1 hrs'.2).2] at hbot_rs; cases hbot_rs
      have hcnt := count_witnesses_in_Ein_Out hUsub_nd Wfn
        (fun x hx => (hW_spec x hx).1) hW_loc (hOut_at_most_one U hU_mem hU_min)
      have hMU : sCard M ≤ sCard U := hrs_card
      omega
    · have hQ_loc : ∀ j ∈ Mlist, Qfn j ∈ Ein ∨ ∃ S ∈ OutSlots, Qfn j ∈ S := by
        intro j hj
        have ⟨hd, hloc⟩ := hQ_spec j hj
        cases hloc with
        | inr ho => exact Or.inr ho
        | inl hWT =>
          left
          refine List.mem_filter.mpr ⟨hWT, decide_eq_true ?_⟩
          intro hmb
          cases List.mem_cons.mp hmb with
          | inl e => exact diffSingle_ne hd e.symm
          | inr hm =>
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
            have hr' := hgap_mem r hr
            cases hbr : G.isBig r with
            | true => exact hhit ⟨j, hj, r, hr, hbr, heq.symm⟩
            | false =>
              have ⟨hw, _⟩ := G.isBig_false_spec r hr'.1 hr'.2 hbr
              have hMj := hd.1
              have hbot_j := G.M_sub_stepBot r hr'.1 hr'.2 j hMj
              have htop_j := (G.step_ssub r hr'.1 hr'.2).1 j hbot_j
              rw [← hw, heq] at htop_j
              rw [hd.2.1] at htop_j; cases htop_j
      have hcnt := count_witnesses_in_Ein_Out hMlist_nd Qfn
        (fun j hj => (hQ_spec j hj).1) hQ_loc (hOut_at_most_one M hM hMmin)
      omega

-- ============================================================================
-- Section 5: Proof of sat*(n, V) >= n + 1 for all n >= 1 (also used in Vhat Case II)
-- ============================================================================

theorem sat_V_ge_n_add_1 {n : Nat} {F : List (SetN n)} (hn : 1 ≤ n) (hsat : VSat F) :
    n + 1 ≤ F.length := by
  have _ := hn
  obtain ⟨hnd, hfree, hmax⟩ := hsat
  by_cases hempty : sEmpty n ∈ F
  · -- F \ {empty} is a chain; it must be a full maximal chain of size n + 1!
    have hchain : ∀ A ∈ F, ∀ B ∈ F, comp A B := by
      intro A hA B hB
      cases inc_or_comp A B with
      | inl hc => exact hc
      | inr hi =>
        exfalso
        exact hfree (sEmpty n) hempty A hA B hB
          ⟨⟨sub_empty A, ne_empty_of_inc hi |>.symm⟩, ⟨sub_empty B, ne_empty_of_inc (inc_symm hi) |>.symm⟩, hi⟩
    have hfull : sFull n ∈ F := by
      by_cases hf : sFull n ∈ F
      · exact hf
      · exfalso
        rcases v_of_add hfree hmax hf with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, c, hc, hv⟩
        · exact inc_ne hv.2.2 (sub_antisymm (sub_full b) hv.1.1 ▸ (sub_antisymm (sub_full c) hv.2.1.1).symm)
        · exact hv.2.2.2 (sub_full c)
    -- Chain from sFull n down to sEmpty n has gap size 1 at every step, giving |F| >= n + 1.
    suffices hlen : ∀ k : Nat, ∀ A ∈ F, sCard A = k → k + 1 ≤ (F.filter (fun X => decide (sCard X ≤ k))).length by
      have h1 := hlen n (sFull n) hfull (sCard_full n)
      have h2 : (F.filter (fun X => decide (sCard X ≤ n))).length ≤ F.length :=
        length_le_of_subset_nodup (nodup_filter_ok _ hnd) (fun X hX => (List.mem_filter.mp hX).1)
      omega
    intro k; induction k with
    | zero =>
      intro A hA hcard
      have hm : A ∈ F.filter (fun X => decide (sCard X ≤ 0)) :=
        List.mem_filter.mpr ⟨hA, decide_eq_true (by omega)⟩
      exact List.length_pos_of_mem hm
    | succ k ih =>
      intro A hA hcard
      have hne : A ≠ sEmpty n := fun e => by rw [e, sCard_empty] at hcard; omega
      obtain ⟨B, hB, _, hBA, hcov⟩ := exists_covered_by hempty ⟨sub_empty A, hne.symm⟩
      obtain ⟨r, hBr, hAr⟩ := ssub_exists hBA
      have heq : A = sInsert B r := by
        cases gap_eq_single_or_two hBA.1 hBr hAr with
        | inl e => exact e
        | inr h2 =>
          exfalso
          have hX_not : sInsert B r ∉ F := by
            intro hX
            have s1 := ssub_insert hBr
            have s2 := ssub_insert_of_ssub_ne hBA.1 hBr hAr h2
            cases hcov (sInsert B r) hX s1.1 s2.1 with
            | inl e => exact s1.2 e.symm
            | inr e => exact s2.2 e
          rcases v_of_add hfree hmax hX_not with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, c, hc, hv⟩
          · cases hchain b hb c hc with
            | inl h => exact hv.2.2.1 h
            | inr h => exact hv.2.2.2 h
          · cases hchain B hB c hc with
            | inl hBc =>
              cases eq_or_ssub_of_sub hBc with
              | inl e => exact hv.2.2.2 (e ▸ (ssub_insert hBr).1)
              | inr s1 =>
                cases hchain A hA c hc with
                | inl hAc => exact hv.2.2.1 (sub_trans (ssub_insert_of_ssub_ne hBA.1 hBr hAr h2).1 hAc)
                | inr hcA =>
                  cases hcov c hc s1.1 hcA with
                  | inl e => exact s1.2 e.symm
                  | inr e => exact hv.2.2.1 (e ▸ (ssub_insert_of_ssub_ne hBA.1 hBr hAr h2).1)
            | inr hcB => exact hv.2.2.2 (sub_trans hcB (ssub_insert hBr).1)
      have hBc : sCard B = k := by
        have := sCard_insert hBr; rw [← heq, hcard] at this; omega
      have hih := ih B hB hBc
      have hA_in : A ∈ F.filter (fun X => decide (sCard X ≤ k + 1)) :=
        List.mem_filter.mpr ⟨hA, decide_eq_true (by omega)⟩
      have hsub_er : ∀ X ∈ F.filter (fun X => decide (sCard X ≤ k)),
          X ∈ (F.filter (fun X => decide (sCard X ≤ k + 1))).erase A := by
        intro X hX
        have ⟨hXF, hXle⟩ := List.mem_filter.mp hX
        have hle' := of_decide_eq_true hXle
        refine List.mem_erase_of_ne (fun e => by rw [e, hcard] at hle'; omega) |>.mpr ?_
        exact List.mem_filter.mpr ⟨hXF, decide_eq_true (by omega)⟩
      have hle_er := length_le_of_subset_nodup (nodup_filter_ok _ hnd) hsub_er
      have hpe := length_erase_pos hA_in
      omega
  · -- empty ∉ F: apply tree_exact_count with OutSlots = []!
    have hfull : sFull n ∈ F := by
      by_cases hf : sFull n ∈ F
      · exact hf
      · exfalso
        rcases v_of_add hfree hmax hf with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, c, hc, hv⟩
        · exact hv.2.2.1 (sub_antisymm (sub_full b) hv.1.1 ▸ hv.2.1.1)
        · exact hv.2.2.2 (sub_full c)
    have htree : ∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, sub X Y → sub X Z → comp Y Z := by
      intro X hX Y hY Z hZ hXY hXZ
      cases inc_or_comp Y Z with
      | inl hc => exact hc
      | inr hi =>
        have hss1 : ssub X Y := ⟨hXY, fun e => hi.1 (e ▸ hXZ)⟩
        have hss2 : ssub X Z := ⟨hXZ, fun e => hi.2 (e ▸ hXY)⟩
        exact False.elim (hfree X hX Y hY Z hZ ⟨hss1, hss2, hi⟩)
    have hcov : ∀ C ∈ F, (∃ B ∈ F, ssub B C) → ∃ B ∈ F, IsCovStep F C B := by
      intro C hC ⟨E, hE, hEC⟩
      obtain ⟨B, hB, _, hBC, hcovB⟩ := exists_covered_by hE hEC
      refine ⟨B, hB, hBC, hcovB, fun r hCr hBr => ?_⟩
      cases gap_eq_single_or_two hBC.1 hBr hCr with
      | inl heq =>
        refine ⟨C, hC, hCr, hBr, fun k hCk hne => ?_⟩
        have := congrFun heq k; simp [sInsert, hne] at this; rw [hCk] at this; exact this.symm
      | inr h2 =>
        have hX_not : sInsert B r ∉ F := by
          intro hX
          have s1 := ssub_insert hBr
          have s2 := ssub_insert_of_ssub_ne hBC.1 hBr hCr h2
          cases hcovB (sInsert B r) hX s1.1 s2.1 with
          | inl e => exact s1.2 e.symm
          | inr e => exact s2.2 e
        rcases v_of_add hfree hmax hX_not with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, c, hc, hv⟩
        · have hBb : ssub B b := ssub_trans (ssub_insert hBr) hv.1
          have hBc : ssub B c := ssub_trans (ssub_insert hBr) hv.2.1
          exact False.elim (hfree B hB b hb c hc ⟨hBb, hBc, hv.2.2⟩)
        · cases inc_or_comp a B with
          | inr hi =>
            exact ⟨a, ha, diffSingle_of_inc_sub_insert hi hv.1.1⟩
          | inl hc_aB =>
            exfalso
            cases hc_aB with
            | inl haB =>
              cases htree a ha B hB c hc haB hv.2.1.1 with
              | inr hcB => exact hv.2.2.2 (sub_trans hcB (ssub_insert hBr).1)
              | inl hBc =>
                cases htree B hB c hc C hC hBc hBC.1 with
                | inl hcC =>
                  cases hcovB c hc hBc hcC with
                  | inl e => exact hv.2.2.2 (e ▸ (ssub_insert hBr).1)
                  | inr e => exact hv.2.2.1 (e ▸ (ssub_insert_of_ssub_ne hBC.1 hBr hCr h2).1)
                | inr hCc => exact hv.2.2.1 (sub_trans (ssub_insert_of_ssub_ne hBC.1 hBr hCr h2).1 hCc)
            | inr hBa =>
              have h1 := sCard_lt_of_ssub hv.1
              have h2' := sCard_le_of_sub hBa
              have h3 := sCard_insert hBr
              have ha_eq_B : a = B := by
                cases eq_or_ssub_of_sub hBa with
                | inl e => exact e.symm
                | inr hs => have := sCard_lt_of_ssub hs; omega
              have hBc : sub B c := ha_eq_B ▸ hv.2.1.1
              cases htree B hB c hc C hC hBc hBC.1 with
              | inl hcC =>
                cases hcovB c hc hBc hcC with
                | inl e => exact hv.2.2.2 (e ▸ (ssub_insert hBr).1)
                | inr e => exact hv.2.2.1 (e ▸ (ssub_insert_of_ssub_ne hBC.1 hBr hCr h2).1)
              | inr hCc => exact hv.2.2.1 (sub_trans (ssub_insert_of_ssub_ne hBC.1 hBr hCr h2).1 hCc)
    have hmin_wit : ∀ U ∈ F, (∀ X ∈ F, ¬ ssub X U) → ∀ x : Fin n, U x = true →
        (∃ W ∈ F, diffSingle U W x) ∨ (∃ S ∈ ([] : List (List (SetN n))), ∃ W ∈ S, diffSingle U W x) := by
      intro U hU hUmin x hUx
      left
      have hX_not : sErase U x ∉ F := fun hX => hUmin (sErase U x) hX (ssub_erase hUx)
      rcases v_of_add hfree hmax hX_not with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, _, _, hv⟩
      · cases inc_or_comp U b with
        | inr hi => exact ⟨b, hb, diffSingle_of_inc_erase_sub hi hv.1.1⟩
        | inl hUb =>
          cases inc_or_comp U c with
          | inr hi => exact ⟨c, hc, diffSingle_of_inc_erase_sub hi hv.2.1.1⟩
          | inl hUc =>
            exfalso
            have h1 : sub U b := hUb.resolve_right (fun hbU => by
              cases eq_or_ssub_of_sub hbU with
              | inl e => exact hv.2.2.1 (e ▸ (hUc.resolve_right (fun hcU =>
                  match eq_or_ssub_of_sub hcU with
                  | Or.inl ec => hv.2.2.2 (ec ▸ e ▸ sub_refl U)
                  | Or.inr hs => hUmin c hc hs)))
              | inr hs => exact hUmin b hb hs)
            have h2 : sub U c := hUc.resolve_right (fun hcU => by
              cases eq_or_ssub_of_sub hcU with
              | inl e => exact hv.2.2.2 (e ▸ h1)
              | inr hs => exact hUmin c hc hs)
            have hss1 : ssub U b := ⟨h1, fun e => hv.2.2.1 (e ▸ h2)⟩
            have hss2 : ssub U c := ⟨h2, fun e => hv.2.2.2 (e ▸ h1)⟩
            exact hfree U hU b hb c hc ⟨hss1, hss2, hv.2.2⟩
      · exact False.elim (hUmin a ha (ssub_trans hv.1 (ssub_erase hUx)))
    have h_one_case : ∀ M ∈ F, (∀ X ∈ F, ¬ ssub X M) → sCard M = 1 →
        1 ≤ ([] : List (List (SetN n))).length ∨ (∃ X ∈ F, ∃ Y ∈ F, inc X Y) := by
      intro _ _ _ _
      right
      rcases v_of_add hfree hmax hempty with ⟨b, hb, c, hc, hv⟩ | ⟨a, ha, _, _, hv⟩
      · exact ⟨b, hb, c, hc, hv.2.2⟩
      · exact False.elim (hv.1.2 (sub_antisymm hv.1.1 (sub_empty a)))
    have hres := tree_exact_count F hnd (sFull n) hfull
      (fun X hX heq => hempty (heq ▸ hX)) (fun X _ => sub_full X)
      htree hcov [] (fun _ _ _ _ h => nomatch h) hmin_wit h_one_case
    rw [sCard_full] at hres
    simpa using hres

-- ============================================================================
-- Section 6: Width-2 Dilworth (two chains of no A3) and A3-free Vhat-sat bound
-- ============================================================================

def IsA3Free {n : Nat} (L : List (SetN n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ¬ (inc a b ∧ inc b c ∧ inc a c)

def IsChain {n : Nat} (L : List (SetN n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, comp a b

-- Walk in the incomparability graph on L (lists vertices excluding start; ends at target):
-- Walk L u v len means there is a sequence u = x_0, x_1, ..., x_len = v in L with inc x_i x_{i+1}.
inductive IncWalk {n : Nat} (L : List (SetN n)) : SetN n → SetN n → Nat → Prop
  | nil {u : SetN n} (hu : u ∈ L) : IncWalk L u u 0
  | cons {u w v : SetN n} {k : Nat} (hu : u ∈ L) (hw : w ∈ L) (hinc : inc u w)
      (hrest : IncWalk L w v k) : IncWalk L u v (k + 1)

theorem incWalk_mem_left {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : u ∈ L := by
  cases h with | nil hu => exact hu | cons hu _ _ _ => exact hu

theorem incWalk_mem_right {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : v ∈ L := by
  induction h with | nil hu => exact hu | cons _ _ _ _ ih => exact ih

theorem incWalk_append {n : Nat} {L : List (SetN n)} {u v w : SetN n} {k1 k2 : Nat}
    (h1 : IncWalk L u v k1) (h2 : IncWalk L v w k2) : IncWalk L u w (k1 + k2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hu hmid hinc _ ih =>
    have := IncWalk.cons hu hmid hinc (ih h2)
    simpa [Nat.succ_add] using this

theorem incWalk_rev {n : Nat} {L : List (SetN n)} {u v : SetN n} {k : Nat}
    (h : IncWalk L u v k) : IncWalk L v u k := by
  induction h with
  | nil hu => exact IncWalk.nil hu
  | @cons u w v k hu hw hinc _ ih =>
    have := incWalk_append ih (IncWalk.cons hw hu (inc_symm hinc) (IncWalk.nil hu))
    exact this

-- Rotate / index-based closed odd walk representation:
-- `w : Nat → SetN n` with period m (w (i + m) = w i), all in L, inc (w i) (w (i + 1)).
def OddClosedWalk {n : Nat} (L : List (SetN n)) (m : Nat) : Prop :=
  m % 2 = 1 ∧ ∃ w : Nat → SetN n,
    (∀ i, w i ∈ L) ∧ (∀ i, w (i + m) = w i) ∧ (∀ i, inc (w i) (w (i + 1)))

theorem no_oddClosedWalk_of_a3Free {n : Nat} {L : List (SetN n)} (ha3 : IsA3Free L) :
    ∀ m : Nat, ¬ OddClosedWalk L m := by
  suffices h : ∀ k : Nat, ∀ m : Nat, m ≤ k → ¬ OddClosedWalk L m by
    intro m; exact h m m (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro m hle ⟨hodd, _⟩; omega
  | succ k ih =>
    intro m hle hw
    obtain ⟨hodd, w, hmem, hper, hstep⟩ := hw
    by_cases h1 : m = 1
    · subst h1
      have h0 := hstep 0; rw [show 0 + 1 = 0 + 1 from rfl, hper 0] at h0
      exact inc_ne h0 rfl
    · by_cases h3 : m = 3
      · subst h3
        have s0 := hstep 0
        have s1 := hstep 1
        have s2 := hstep 2
        have e3 : w 3 = w 0 := hper 0
        rw [e3] at s2
        exact ha3 (w 0) (hmem 0) (w 1) (hmem 1) (w 2) (hmem 2) ⟨s0, s1, inc_symm s2⟩
      · have hm5 : 5 ≤ m := by omega
        -- Helper: period mod m
        have wmod : ∀ i, w (i % m) = w i := by
          intro i
          have haux : ∀ q r, w (q * m + r) = w r := by
            intro q; induction q with
            | zero => intro r; simp
            | succ q ihq =>
              intro r
              have heq : (q + 1) * m + r = (q * m + r) + m := by
                rw [Nat.succ_mul]; omega
              rw [heq, hper, ihq]
          have hdiv := (Nat.div_add_mod i m).symm
          have hmul : m * (i / m) = (i / m) * m := Nat.mul_comm _ _
          have := haux (i / m) (i % m)
          rw [← hmul, ← hdiv] at this
          exact this.symm
        -- For every i, w i and w (i + 2) are comparable and distinct!
        have hcomp2 : ∀ i, comp (w i) (w (i + 2)) := by
          intro i
          cases inc_or_comp (w i) (w (i + 2)) with
          | inl hc => exact hc
          | inr hi =>
            exfalso
            exact ha3 (w i) (hmem i) (w (i + 1)) (hmem (i + 1)) (w (i + 2)) (hmem (i + 2))
              ⟨hstep i, hstep (i + 1), hi⟩
        have hne2 : ∀ i, w i ≠ w (i + 2) := by
          intro i heq
          -- Shortcut closed walk of length m - 2 starting at i + 2!
          let m' := m - 2
          have hm'_pos : 3 ≤ m' := by omega
          let w' : Nat → SetN n := fun t => w (i + 2 + t % m')
          apply ih m' (by omega)
          refine ⟨by omega, w', fun t => hmem _, ?_, ?_⟩
          · intro t; simp only [w', Nat.add_mod_right]
          · intro t
            have ht : t % m' < m' := Nat.mod_lt _ (by omega)
            by_cases hlast : t % m' + 1 = m'
            · have hnext : (t + 1) % m' = 0 := by
                have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                rw [h1', hlast, Nat.mod_self]
              simp only [w', hnext, Nat.add_zero]
              have hidx : i + 2 + t % m' + 1 = i + m := by omega
              have hs := hstep (i + 2 + t % m')
              rw [hidx, hper i, heq] at hs
              exact hs
            · have hnext : (t + 1) % m' = t % m' + 1 := by
                have hlt : t % m' + 1 < m' := by omega
                have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                rw [h1', Nat.mod_eq_of_lt hlt]
              simp only [w', hnext]
              have hidx : i + 2 + (t % m' + 1) = (i + 2 + t % m') + 1 := by omega
              rw [hidx]; exact hstep _
        -- For every i, w i and w (i + 3) are comparable and distinct!
        have hcomp3 : ∀ i, comp (w i) (w (i + 3)) := by
          intro i
          cases inc_or_comp (w i) (w (i + 3)) with
          | inl hc => exact hc
          | inr hi =>
            exfalso
            let m' := m - 2
            have hm'_pos : 3 ≤ m' := by omega
            let w' : Nat → SetN n := fun t => w (i + 3 + t % m')
            apply ih m' (by omega)
            refine ⟨by omega, w', fun t => hmem _, ?_, ?_⟩
            · intro t; simp only [w', Nat.add_mod_right]
            · intro t
              have ht : t % m' < m' := Nat.mod_lt _ (by omega)
              by_cases hlast : t % m' + 1 = m'
              · have hnext : (t + 1) % m' = 0 := by
                  have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                  rw [h1', hlast, Nat.mod_self]
                simp only [w', hnext, Nat.add_zero]
                have hidx : i + 3 + t % m' = i + m := by omega
                rw [hidx, hper i]; exact hi
              · have hnext : (t + 1) % m' = t % m' + 1 := by
                  have hlt : t % m' + 1 < m' := by omega
                  have h1' : (t + 1) % m' = (t % m' + 1) % m' := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m' by omega)]
                  rw [h1', Nat.mod_eq_of_lt hlt]
                simp only [w', hnext]
                have hidx : i + 3 + (t % m' + 1) = (i + 3 + t % m') + 1 := by omega
                rw [hidx]; exact hstep _
        have hne3 : ∀ i, w i ≠ w (i + 3) := by
          intro i heq
          have s0 := hstep i
          have s1 := hstep (i + 1)
          have s2 := hstep (i + 2)
          rw [show i + 2 + 1 = i + 3 by omega, ← heq] at s2
          exact ha3 (w i) (hmem i) (w (i + 1)) (hmem (i + 1)) (w (i + 2)) (hmem (i + 2))
            ⟨s0, s1, inc_symm s2⟩
        have hss2_step : ∀ (u : Nat → SetN n),
            (∀ i, inc (u i) (u (i + 1))) →
            (∀ i, comp (u i) (u (i + 2))) → (∀ i, u i ≠ u (i + 2)) →
            (∀ i, comp (u i) (u (i + 3))) → (∀ i, u i ≠ u (i + 3)) →
            (∀ i, ssub (u i) (u (i + 2)) → ssub (u (i + 1)) (u (i + 3))) := by
          intro u hst hc2 hn2 hc3 hn3 i hss
          have h03 : ssub (u i) (u (i + 3)) := by
            cases hc3 i with
            | inl h => exact ⟨h, hn3 i⟩
            | inr h =>
              exfalso
              have := sub_trans h hss.1
              exact (hst (i + 2)).2 this
          cases hc2 (i + 1) with
          | inl h => exact ⟨h, hn2 (i + 1)⟩
          | inr h =>
            exfalso
            have h' : sub (u (i + 3)) (u (i + 1)) := by simpa [Nat.add_assoc] using h
            have := sub_trans h03.1 h'
            exact (hst i).1 this
        have hcontra : ∀ (u : Nat → SetN n),
            (∀ i, u (i + m) = u i) →
            (∀ i, inc (u i) (u (i + 1))) →
            (∀ i, comp (u i) (u (i + 2))) → (∀ i, u i ≠ u (i + 2)) →
            (∀ i, comp (u i) (u (i + 3))) → (∀ i, u i ≠ u (i + 3)) →
            ssub (u 0) (u 2) → False := by
          intro u hup hst hc2 hn2 hc3 hn3 h02
          have hall : ∀ t : Nat, ssub (u t) (u (t + 2)) := by
            intro t; induction t with
            | zero => exact h02
            | succ t iht => exact hss2_step u hst hc2 hn2 hc3 hn3 t iht
          have hchain : ∀ r : Nat, ssub (u 0) (u (2 * (r + 1))) := by
            intro r; induction r with
            | zero => simpa using h02
            | succ r ihr =>
              exact ssub_trans ihr (by simpa [Nat.mul_succ, Nat.add_assoc] using hall (2 * (r + 1)))
          have hm1 := hchain (m / 2 - 1)
          have hidx : 2 * (m / 2 - 1 + 1) = m - 1 := by omega
          rw [hidx] at hm1
          have hs := hst (m - 1)
          rw [show m - 1 + 1 = 0 + m by omega, hup 0] at hs
          exact hs.2 hm1.1
        cases hcomp2 0 with
        | inl h => exact hcontra w hper hstep hcomp2 hne2 hcomp3 hne3 ⟨h, hne2 0⟩
        | inr h =>
          -- Reverse walk!
          let wr : Nat → SetN n := fun i => w (m + 2 - i % m)
          have hwr_per : ∀ i, wr (i + m) = wr i := fun i => by simp only [wr, Nat.add_mod_right]
          have hwr_step : ∀ i, inc (wr i) (wr (i + 1)) := by
            intro i
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            by_cases hlast : i % m + 1 = m
            · have hnext : (i + 1) % m = 0 := by
                have h1' : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
                rw [h1', hlast, Nat.mod_self]
              simp only [wr, hnext, Nat.sub_zero]
              have e1 : w (m + 2 - i % m) = w 3 := by
                have hsub : m + 2 - i % m = 3 := by omega
                rw [hsub]
              have e2 : w (m + 2) = w 2 := by rw [show m + 2 = 2 + m by omega, hper]
              rw [e1, e2]; exact inc_symm (hstep 2)
            · have hnext : (i + 1) % m = i % m + 1 := by
                have hlt : i % m + 1 < m := by omega
                have h1' : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
                rw [h1', Nat.mod_eq_of_lt hlt]
              simp only [wr, hnext]
              have hsub : m + 2 - i % m = (m + 2 - (i % m + 1)) + 1 := by omega
              rw [hsub]; exact inc_symm (hstep _)
          have hwr_add : ∀ i d, d < m → wr (i + d) = w (2 * m + 2 - i % m - d) := by
            intro i d hd
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            simp only [wr]
            by_cases hle' : i % m + d < m
            · have hmod' : (i + d) % m = i % m + d := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hle']
              rw [hmod']
              have h1' : 2 * m + 2 - i % m - d = (m + 2 - (i % m + d)) + m := by omega
              rw [h1', hper]
            · have hmod' : (i + d) % m = i % m + d - m := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
                have hlt : i % m + d - m < m := by omega
                have hsum : i % m + d = (i % m + d - m) + m := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
                exact (Nat.add_sub_cancel _ _).symm
              rw [hmod']
              have h1' : m + 2 - (i % m + d - m) = 2 * m + 2 - i % m - d := by omega
              rw [h1']
          have hwr_c2 : ∀ i, comp (wr i) (wr (i + 2)) := by
            intro i
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)]
            rw [hwr_add i 2 (by omega)]
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 2) + 2 := by omega
            rw [h1']; exact comp_symm (hcomp2 _)
          have hwr_n2 : ∀ i, wr i ≠ wr (i + 2) := by
            intro i heq
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)] at heq
            rw [hwr_add i 2 (by omega)] at heq
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 2) + 2 := by omega
            rw [h1'] at heq; exact hne2 _ heq.symm
          have hwr_c3 : ∀ i, comp (wr i) (wr (i + 3)) := by
            intro i
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)]
            rw [hwr_add i 3 (by omega)]
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 3) + 3 := by omega
            rw [h1']; exact comp_symm (hcomp3 _)
          have hwr_n3 : ∀ i, wr i ≠ wr (i + 3) := by
            intro i heq
            rw [show wr i = w (2 * m + 2 - i % m) by
              simpa using hwr_add i 0 (by omega)] at heq
            rw [hwr_add i 3 (by omega)] at heq
            have hi : i % m < m := Nat.mod_lt _ (by omega)
            have h1' : 2 * m + 2 - i % m = (2 * m + 2 - i % m - 3) + 3 := by omega
            rw [h1'] at heq; exact hne3 _ heq.symm
          have hwr02 : ssub (wr 0) (wr 2) := by
            have e0 : wr 0 = w 2 := by
              show w (m + 2 - 0 % m) = w 2
              rw [Nat.zero_mod, Nat.sub_zero, show m + 2 = 2 + m by omega, hper 2]
            have e2 : wr 2 = w 0 := by
              show w (m + 2 - 2 % m) = w 0
              rw [Nat.mod_eq_of_lt (show 2 < m by omega), Nat.add_sub_cancel, show m = 0 + m by omega, hper 0]
            rw [e0, e2]; exact ⟨h, (hne2 0).symm⟩
          exact hcontra wr hwr_per hwr_step hwr_c2 hwr_n2 hwr_c3 hwr_n3 hwr02

theorem no_odd_incWalk_self {n : Nat} {L : List (SetN n)} (ha3 : IsA3Free L)
    {u : SetN n} {k : Nat} (hw : IncWalk L u u k) (hodd : k % 2 = 1) : False := by
  -- Extract a periodic function w : Nat → SetN n from IncWalk L u u k!
  have hget : ∀ (a b : SetN n) (len : Nat), IncWalk L a b len →
      ∃ f : Nat → SetN n, f 0 = a ∧ f len = b ∧
        (∀ i ≤ len, f i ∈ L) ∧ (∀ i < len, inc (f i) (f (i + 1))) := by
    intro a b len h
    induction h with
    | @nil x hx =>
      exact ⟨fun _ => x, rfl, rfl, fun _ _ => hx, fun _ hi => by omega⟩
    | @cons x y z len hx _ hinc _ ih =>
      obtain ⟨f, hf0, hflen, hfmem, hfstep⟩ := ih
      refine ⟨fun i => match i with | 0 => x | j + 1 => f j, rfl, hflen, ?_, ?_⟩
      · intro i hi; cases i with | zero => exact hx | succ j => exact hfmem j (by omega)
      · intro i hi; cases i with
        | zero => simpa [hf0] using hinc
        | succ j => exact hfstep j (by omega)
  obtain ⟨f, hf0, hfk, hfmem, hfstep⟩ := hget u u k hw
  have hk_pos : 0 < k := by omega
  let w : Nat → SetN n := fun i => f (i % k)
  apply no_oddClosedWalk_of_a3Free ha3 k
  refine ⟨hodd, w, fun i => hfmem _ (Nat.le_of_lt (Nat.mod_lt _ hk_pos)),
    fun i => by simp only [w, Nat.add_mod_right], ?_⟩
  intro i
  have hi : i % k < k := Nat.mod_lt _ hk_pos
  by_cases hlast : i % k + 1 = k
  · have hnext : (i + 1) % k = 0 := by
      by_cases hk1 : k = 1
      · subst hk1; simp [Nat.mod_one]
      · have h1' : (i + 1) % k = (i % k + 1) % k := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
        rw [h1', hlast, Nat.mod_self]
    simp only [w, hnext, hf0]
    have hs := hfstep (i % k) hi
    rw [hlast, hfk] at hs
    exact hs
  · have hnext : (i + 1) % k = i % k + 1 := by
      have hlt : i % k + 1 < k := by omega
      have h1' : (i + 1) % k = (i % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
      rw [h1', Nat.mod_eq_of_lt hlt]
    simp only [w, hnext]; exact hfstep (i % k) hi

private noncomputable local instance (priority := low) (p : Prop) : Decidable p :=
  Classical.propDecidable p

-- Width <= 2 Dilworth theorem: any A3-free list L is covered by two chains C1, C2!
theorem two_chains_of_a3Free {n : Nat} (L : List (SetN n)) (ha3 : IsA3Free L) :
    ∃ (C1 C2 : List (SetN n)),
      IsChain C1 ∧ IsChain C2 ∧
      (∀ x ∈ C1, x ∈ L) ∧ (∀ x ∈ C2, x ∈ L) ∧
      (∀ x ∈ L, x ∈ C1 ∨ x ∈ C2) := by
  suffices h : ∀ k : Nat, ∀ S : List (SetN n), S.length ≤ k → IsA3Free S →
      ∃ (C1 C2 : List (SetN n)),
        IsChain C1 ∧ IsChain C2 ∧
        (∀ x ∈ C1, x ∈ S) ∧ (∀ x ∈ C2, x ∈ S) ∧
        (∀ x ∈ S, x ∈ C1 ∨ x ∈ C2) by
    exact h L.length L (Nat.le_refl _) ha3
  intro k
  induction k with
  | zero =>
    intro S hle _
    cases S with
    | nil => exact ⟨[], [], fun _ h _ _ => (nomatch h), fun _ h _ _ => (nomatch h),
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | cons _ _ => simp at hle
  | succ k ih =>
    intro S hle hSa3
    cases S with
    | nil => exact ⟨[], [], fun _ h _ _ => (nomatch h), fun _ h _ _ => (nomatch h),
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | cons u rest =>
      letI : DecidablePred (fun v : SetN n => ∃ t, IncWalk (u :: rest) u v t) := inferInstance
      letI : DecidablePred (fun v : SetN n => ∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0) := inferInstance
      let compS := (u :: rest).filter (fun v => decide (∃ t, IncWalk (u :: rest) u v t))
      let otherS := (u :: rest).filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t)))
      have hu_comp : u ∈ compS :=
        List.mem_filter.mpr ⟨List.mem_cons_self .., decide_eq_true ⟨0, IncWalk.nil (List.mem_cons_self ..)⟩⟩
      have hother_lt : otherS.length ≤ k := by
        have hlen : otherS.length ≤ rest.length := by
          have : otherS = rest.filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t))) := by
            simp only [otherS, List.filter_cons]
            have h1 : decide (∃ t, IncWalk (u :: rest) u u t) = true :=
              decide_eq_true ⟨0, IncWalk.nil (List.mem_cons_self ..)⟩
            simp [h1]
          rw [this]; exact List.length_filter_le _ _
        simp only [List.length_cons] at hle; omega
      have hother_a3 : IsA3Free otherS := fun a ha b hb c hc =>
        hSa3 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 c (List.mem_filter.mp hc).1
      obtain ⟨D1, D2, hD1c, hD2c, hD1sub, hD2sub, hDcov⟩ := ih otherS hother_lt hother_a3
      let C1 := compS.filter (fun v => decide (∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0))
      let C2 := compS.filter (fun v => Bool.not (decide (∃ t, IncWalk (u :: rest) u v t ∧ t % 2 = 0)))
      have hcross : ∀ a ∈ compS, ∀ b ∈ otherS, comp a b := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t, ht⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
          have hbS := (List.mem_filter.mp hb).1
          have hnot : ¬ ∃ t', IncWalk (u :: rest) u b t' := by
            intro hex; have hd := (List.mem_filter.mp hb).2
            rw [decide_eq_true hex] at hd; cases hd
          exact hnot ⟨t + 1, incWalk_append ht (IncWalk.cons (incWalk_mem_right ht) hbS hi (IncWalk.nil hbS))⟩
      have hC1c : IsChain C1 := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t1, h1, hp1⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
          obtain ⟨t2, h2, hp2⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
          have hwalk := incWalk_append h1 (incWalk_append (IncWalk.cons (incWalk_mem_right h1) (incWalk_mem_right h2) hi (IncWalk.nil (incWalk_mem_right h2))) (incWalk_rev h2))
          exact no_odd_incWalk_self hSa3 hwalk (by omega)
      have hC2c : IsChain C2 := by
        intro a ha b hb
        cases inc_or_comp a b with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨t1, h1⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
          obtain ⟨t2, h2⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
          have hp1 : t1 % 2 = 1 := by
            have hne : t1 % 2 ≠ 0 := fun hz => by
              have hd := (List.mem_filter.mp ha).2
              rw [decide_eq_true ⟨t1, h1, hz⟩] at hd; cases hd
            omega
          have hp2 : t2 % 2 = 1 := by
            have hne : t2 % 2 ≠ 0 := fun hz => by
              have hd := (List.mem_filter.mp hb).2
              rw [decide_eq_true ⟨t2, h2, hz⟩] at hd; cases hd
            omega
          have hwalk := incWalk_append h1 (incWalk_append (IncWalk.cons (incWalk_mem_right h1) (incWalk_mem_right h2) hi (IncWalk.nil (incWalk_mem_right h2))) (incWalk_rev h2))
          exact no_odd_incWalk_self hSa3 hwalk (by omega)
      refine ⟨C1 ++ D1, C2 ++ D2, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
        · exact hC1c a ha1 b hb1
        · exact hcross a (List.mem_filter.mp ha1).1 b (hD1sub b hb2)
        · exact comp_symm (hcross b (List.mem_filter.mp hb1).1 a (hD1sub a ha2))
        · exact hD1c a ha2 b hb2
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
        · exact hC2c a ha1 b hb1
        · exact hcross a (List.mem_filter.mp ha1).1 b (hD2sub b hb2)
        · exact comp_symm (hcross b (List.mem_filter.mp hb1).1 a (hD2sub a ha2))
        · exact hD2c a ha2 b hb2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact (List.mem_filter.mp (List.mem_filter.mp h1).1).1
        · exact (List.mem_filter.mp (hD1sub x h2)).1
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact (List.mem_filter.mp (List.mem_filter.mp h1).1).1
        · exact (List.mem_filter.mp (hD2sub x h2)).1
      · intro x hx
        by_cases hrc : ∃ t, IncWalk (u :: rest) u x t
        · have hxc : x ∈ compS := List.mem_filter.mpr ⟨hx, decide_eq_true hrc⟩
          by_cases hev : ∃ t, IncWalk (u :: rest) u x t ∧ t % 2 = 0
          · exact Or.inl (List.mem_append_left _ (List.mem_filter.mpr ⟨hxc, decide_eq_true hev⟩))
          · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hxc, by rw [decide_eq_false hev]; rfl⟩))
        · have hxo : x ∈ otherS := List.mem_filter.mpr ⟨hx, by rw [decide_eq_false hrc]; rfl⟩
          cases hDcov x hxo with
          | inl h1 => exact Or.inl (List.mem_append_right _ h1)
          | inr h2 => exact Or.inr (List.mem_append_right _ h2)

-- Empty and Full must belong to every Vhat-saturated family!
theorem lemma_empty_full_mem {n : Nat} {F : List (SetN n)} (hsat : VHatSat F) :
    sEmpty n ∈ F ∧ sFull n ∈ F := by
  obtain ⟨_, hfree, hmax⟩ := hsat
  constructor
  · by_cases h : sEmpty n ∈ F
    · exact h
    · exfalso
      rcases vhat_of_add hfree hmax h with ⟨_, _, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, _, hv⟩
      · exact ne_empty_of_inc (inc_symm hv.2.1) rfl
      · exact ne_empty_of_inc hv.1.2.2 rfl
      · exact ne_empty_of_inc hv.2.1 rfl
  · by_cases h : sFull n ∈ F
    · exact h
    · exfalso
      rcases vhat_of_add hfree hmax h with ⟨_, _, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, _, hv⟩
      · exact hv.1.1.2 (sub_antisymm (sub_full _) hv.1.1.1).symm
      · exact ne_full_of_inc (inc_symm hv.2.2.1) rfl
      · exact ne_full_of_inc hv.2.1 rfl

-- If F is A3-free and Vhat-saturated on n >= 3, then F.length >= n + 2!
theorem a3Free_vhatSat_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 3 ≤ n)
    (hsat : VHatSat F) (ha3 : IsA3Free F) : n + 2 ≤ F.length := by
  have ⟨hempty, hfull⟩ := lemma_empty_full_mem hsat
  obtain ⟨hnd, hfree, hmax⟩ := hsat
  obtain ⟨C1, C2, hC1c, hC2c, hC1sub, hC2sub, hcov⟩ := two_chains_of_a3Free F ha3
  -- Extend C1 with empty and full (still a chain!)
  let ch : List (SetN n) := sEmpty n :: sFull n :: C1
  have hch_chain : IsChain ch := by
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha1
    · exact Or.inl (sub_empty b)
    · rcases List.mem_cons.mp ha1 with rfl | ha2
      · exact Or.inr (sub_full b)
      · rcases List.mem_cons.mp hb with rfl | hb1
        · exact Or.inr (sub_empty a)
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · exact Or.inl (sub_full a)
          · exact hC1c a ha2 b hb2
  have hch_sub : ∀ x ∈ ch, x ∈ F := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hempty
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact hfull
      · exact hC1sub x hx2
  -- Every covering step in ch has gap size 1 (else sInsert B r1 and sInsert B r2 are both in C2, contradicting hC2c!).
  have hstep_len : ∀ k : Nat, ∀ A ∈ ch, sCard A = k →
      k + 1 ≤ (F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ k))).length := by
    intro k; induction k with
    | zero =>
      intro A hA hcard
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hch_sub A hA, decide_eq_true ⟨hA, by omega⟩⟩)
    | succ k ih =>
      intro A hA hcard
      have hne : A ≠ sEmpty n := fun e => by rw [e, sCard_empty] at hcard; omega
      obtain ⟨B, hB, _, hBA, hcovB⟩ := exists_covered_by (L := ch) (List.mem_cons_self ..) ⟨sub_empty A, hne.symm⟩
      obtain ⟨r, hBr, hAr⟩ := ssub_exists hBA
      have hno_gap : ∀ X : SetN n, X ∉ F → (∀ Y ∈ ch, comp X Y) → False := by
        intro X hX hcomp
        have hnot_in_ch : ∀ Y ∈ F, inc X Y → Y ∈ C2 := by
          intro Y hY hXY
          cases hcov Y hY with
          | inl h1 =>
            exfalso
            have hc := hcomp Y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
            cases hc with | inl h => exact hXY.1 h | inr h => exact hXY.2 h
          | inr h2 => exact h2
        rcases vhat_of_add hfree hmax hX with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
        · -- b || c, d || b, d || c: ALL THREE are in F!
          exact ha3 b hb c hc d hd ⟨hv.1.2.2, inc_symm hv.2.2.2, inc_symm hv.2.2.1⟩
        · -- X || c, X || d, c || d => c, d ∈ C2, contradicting hC2c!
          have h1 := hnot_in_ch c hc hv.1.2.2
          have h2 := hnot_in_ch d hd (inc_symm hv.2.2.1)
          cases hC2c c h1 d h2 with | inl h => exact hv.2.2.2.2 h | inr h => exact hv.2.2.2.1 h
        · -- X || a, X || b, a ⊂ b: wait, X || b, X || c, b || c => b, c ∈ C2!
          have h1 := hnot_in_ch b hb hv.2.2.1
          have h2 := hnot_in_ch c hc hv.2.2.2
          cases hC2c b h1 c h2 with | inl h => exact hv.1.2.2.1 h | inr h => exact hv.1.2.2.2 h
      have heq : A = sInsert B r := by
        cases gap_eq_single_or_two hBA.1 hBr hAr with
        | inl e => exact e
        | inr h2 =>
          obtain ⟨r2, hBr2, hAr2, hr2ne⟩ := h2
          have hX1_not_ch : sInsert B r ∉ ch := by
            intro hm
            have s1 := ssub_insert hBr
            have s2 := ssub_insert_of_ssub_ne hBA.1 hBr hAr ⟨r2, hBr2, hAr2, hr2ne⟩
            cases hcovB _ hm s1.1 s2.1 with | inl e => exact s1.2 e.symm | inr e => exact s2.2 e
          have hX2_not_ch : sInsert B r2 ∉ ch := by
            intro hm
            have s1 := ssub_insert hBr2
            have s2 := ssub_insert_of_ssub_ne hBA.1 hBr2 hAr2 ⟨r, hBr, hAr, hr2ne.symm⟩
            cases hcovB _ hm s1.1 s2.1 with | inl e => exact s1.2 e.symm | inr e => exact s2.2 e
          have hcomp_ins : ∀ i : Fin n, B i = false → A i = true → ∀ Y ∈ ch, comp (sInsert B i) Y := by
            intro i hBi hAi Y hY
            cases hch_chain B hB Y hY with
            | inl hBY =>
              cases eq_or_ssub_of_sub hBY with
              | inl e => exact Or.inr (e ▸ (ssub_insert hBi).1)
              | inr s1 =>
                cases hch_chain A hA Y hY with
                | inl hAY => exact Or.inl (sub_trans (sub_insert_of_sub hBA.1 hAi) hAY)
                | inr hYA =>
                  cases hcovB Y hY s1.1 hYA with
                  | inl e => exact False.elim (s1.2 e.symm)
                  | inr e => exact Or.inl (e ▸ sub_insert_of_sub hBA.1 hAi)
            | inr hYB => exact Or.inr (sub_trans hYB (ssub_insert hBi).1)
          have hX1_F : sInsert B r ∈ F := by
            by_cases h : sInsert B r ∈ F
            · exact h
            · exact False.elim (hno_gap _ h (hcomp_ins r hBr hAr))
          have hX2_F : sInsert B r2 ∈ F := by
            by_cases h : sInsert B r2 ∈ F
            · exact h
            · exact False.elim (hno_gap _ h (hcomp_ins r2 hBr2 hAr2))
          have hX1_C2 : sInsert B r ∈ C2 := by
            cases hcov _ hX1_F with
            | inl h => exact False.elim (hX1_not_ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            | inr h => exact h
          have hX2_C2 : sInsert B r2 ∈ C2 := by
            cases hcov _ hX2_F with
            | inl h => exact False.elim (hX2_not_ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            | inr h => exact h
          exfalso
          cases hC2c _ hX1_C2 _ hX2_C2 with
          | inl hs =>
            have := hs r (by simp [sInsert])
            simp [sInsert, hr2ne.symm] at this; rw [hBr] at this; cases this
          | inr hs =>
            have := hs r2 (by simp [sInsert])
            simp [sInsert, hr2ne] at this; rw [hBr2] at this; cases this
      have hBc : sCard B = k := by
        have := sCard_insert hBr; rw [← heq, hcard] at this; omega
      have hih := ih B hB hBc
      have hA_in : A ∈ F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ k + 1)) :=
        List.mem_filter.mpr ⟨hch_sub A hA, decide_eq_true ⟨hA, by omega⟩⟩
      have hsub_er : ∀ X ∈ F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ k)),
          X ∈ (F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ k + 1))).erase A := by
        intro X hX
        have ⟨hXF, hXd⟩ := List.mem_filter.mp hX
        have ⟨hXc, hXle⟩ := of_decide_eq_true hXd
        exact List.mem_erase_of_ne (fun e => by rw [e, hcard] at hXle; omega) |>.mpr
          (List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨hXc, by omega⟩⟩)
      have hle_er := length_le_of_subset_nodup (nodup_filter_ok _ hnd) hsub_er
      have hpe := length_erase_pos hA_in
      omega
  -- Now |ch ∩ F| >= n + 1; also F ≠ ch (else adding a 1-element set outside ch fails to create A3 since n >= 3!).
  have hch_len : n + 1 ≤ (F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ n))).length :=
    hstep_len n (sFull n) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (sCard_full n)
  let chF := F.filter (fun X => decide (X ∈ ch ∧ sCard X ≤ n))
  have hchF_len : n + 1 ≤ chF.length := hch_len
  have hex_out : ∃ Z ∈ F, Z ∉ ch := by
    by_cases h : ∃ Z ∈ F, Z ∉ ch
    · exact h
    · exfalso
      -- Every element of F is in ch, so F is a chain!
      have hFchain : IsChain F := by
        intro a ha b hb
        have hac : a ∈ ch := by by_cases hm : a ∈ ch; exact hm; exact False.elim (h ⟨a, ha, hm⟩)
        have hbc : b ∈ ch := by by_cases hm : b ∈ ch; exact hm; exact False.elim (h ⟨b, hb, hm⟩)
        exact hch_chain a hac b hbc
      -- Find singleton 1st element {r1} in F (sCard = 1) and pick r2 ≠ r1; {r2} ∉ F!
      have hne_full : sFull n ≠ sEmpty n := (empty_ne_full (by omega)).symm
      obtain ⟨S1, hS1, hE_S1, _, hcov1⟩ := exists_covering_above (L := F) hfull ⟨sub_empty (sFull n), hne_full.symm⟩
      obtain ⟨r1, hE1, hS1r1⟩ := ssub_exists hE_S1
      have hS1_card : sCard S1 = 1 := by
        cases gap_eq_single_or_two (sub_empty S1) hE1 hS1r1 with
        | inl heq => rw [heq, sCard_insert hE1, sCard_empty]
        | inr h2 =>
          obtain ⟨r2, _, hS1r2, hr2ne⟩ := h2
          exfalso
          have hX_not : sInsert (sEmpty n) r1 ∉ F := by
            intro hm
            have s1 := ssub_insert (A := sEmpty n) (i := r1) rfl
            have s2 := ssub_insert_of_ssub_ne (sub_empty S1) rfl hS1r1 ⟨r2, rfl, hS1r2, hr2ne⟩
            cases hcov1 _ hm s1.1 s2.1 with | inl e => exact s1.2 e.symm | inr e => exact s2.2 e
          rcases vhat_of_add hfree hmax hX_not with ⟨b, hb, c, hc, _, _, hv⟩ | ⟨_, _, c, hc, d, hd, hv⟩ | ⟨_, _, b, hb, c, hc, hv⟩
          · cases hFchain b hb c hc with | inl h' => exact hv.1.2.2.1 h' | inr h' => exact hv.1.2.2.2 h'
          · cases hFchain c hc d hd with | inl h' => exact hv.2.2.2.2 h' | inr h' => exact hv.2.2.2.1 h'
          · cases hFchain b hb c hc with | inl h' => exact hv.1.2.2.1 h' | inr h' => exact hv.1.2.2.2 h'
      let r2 : Fin n := ⟨(r1.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hr2ne : r2 ≠ r1 := by
        intro heq; have hv := congrArg Fin.val heq
        change (r1.val + 1) % n = r1.val at hv
        by_cases hc : r1.val + 1 < n
        · rw [Nat.mod_eq_of_lt hc] at hv; omega
        · have : r1.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hr2_not : sInsert (sEmpty n) r2 ∉ F := by
        intro hm
        cases hFchain S1 hS1 _ hm with
        | inl hs =>
          have := hs r1 hS1r1; simp [sInsert, sEmpty, hr2ne.symm] at this
        | inr hs =>
          have hr2_S1 := hs r2 (by simp [sInsert])
          have hsub : sub (sInsert (sEmpty n) r1) S1 := sub_insert_of_sub (sub_empty S1) hS1r1
          have hlt := countP_lt (fun k _ hk => hsub k hk) (List.mem_finRange r2)
            (by simp [sInsert, sEmpty, hr2ne]) hr2_S1
          change sCard (sInsert (sEmpty n) r1) < sCard S1 at hlt
          rw [sCard_insert (show sEmpty n r1 = false from rfl), sCard_empty, hS1_card] at hlt
          omega
      rcases vhat_of_add hfree hmax hr2_not with ⟨b, hb, c, hc, _, _, hv⟩ | ⟨_, _, c, hc, d, hd, hv⟩ | ⟨_, _, b, hb, c, hc, hv⟩
      · cases hFchain b hb c hc with | inl h' => exact hv.1.2.2.1 h' | inr h' => exact hv.1.2.2.2 h'
      · cases hFchain c hc d hd with | inl h' => exact hv.2.2.2.2 h' | inr h' => exact hv.2.2.2.1 h'
      · cases hFchain b hb c hc with | inl h' => exact hv.1.2.2.1 h' | inr h' => exact hv.1.2.2.2 h'
  obtain ⟨Z, hZF, hZnc⟩ := hex_out
  have hsub_er : ∀ X ∈ chF, X ∈ F.erase Z := by
    intro X hX
    have ⟨hXF, hXd⟩ := List.mem_filter.mp hX
    have ⟨hXc, _⟩ := of_decide_eq_true hXd
    exact List.mem_erase_of_ne (fun e => hZnc (show Z ∈ ch by rw [← e]; exact hXc)) |>.mpr hXF
  have hle := length_le_of_subset_nodup (nodup_filter_ok _ hnd) hsub_er
  have hpe := length_erase_pos hZF
  omega

-- ============================================================================
-- Section 7: Ivan-Jaffe Vhat structure + strengthened Count 1 + Exact bound
-- ============================================================================

def IsAntichain {n : Nat} (A : List (SetN n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → inc x y

def IsMaxAntichain {n : Nat} (F A : List (SetN n)) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x ∈ F) ∧ IsAntichain A ∧
  ∀ x ∈ F, ∃ a ∈ A, comp x a

noncomputable def upperOf {n : Nat} (F A : List (SetN n)) : List (SetN n) :=
  F.filter (fun X => decide (∃ a ∈ A, ssub a X))

noncomputable def lowerTree {n : Nat} (F : List (SetN n)) (A : SetN n) : List (SetN n) :=
  F.filter (fun X => decide (X ≠ sEmpty n ∧ sub X A))

def IsSeparator {n : Nat} (F : List (SetN n)) (S : SetN n) : Prop :=
  S ≠ sEmpty n ∧ S ≠ sFull n ∧ ∀ X ∈ F, comp S X

def IsInseparable {n : Nat} (F : List (SetN n)) : Prop :=
  ∀ S : SetN n, ¬ IsSeparator F S

-- Clean version requiring sCard M >= 2 (which ensures sErase M i ≠ empty and sErase M i ∉ F!).
theorem lemma_minimal_ge2 {n : Nat} {F : List (SetN n)} (hsat : VHatSat F)
    {M : SetN n} (hM : M ∈ F) (hMcard : 2 ≤ sCard M)
    (hMmin : ∀ X ∈ F, X ≠ sEmpty n → ¬ ssub X M)
    {i : Fin n} (hMi : M i = true) :
    ∃ Q ∈ F, Q ≠ sEmpty n ∧ diffSingle M Q i := by
  obtain ⟨_, hfree, hmax⟩ := hsat
  have hXe : sErase M i ≠ sEmpty n := by
    intro heq
    have hce := sCard_erase hMi
    rw [heq, sCard_empty] at hce; omega
  have hX_not : sErase M i ∉ F := fun hX => hMmin _ hX hXe (ssub_erase hMi)
  rcases vhat_of_add hfree hmax hX_not with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
  · -- sErase M i at bottom of V: b, c above it, d incomparable to all
    cases inc_or_comp M b with
    | inr hi => exact ⟨b, hb, ne_empty_of_inc (inc_symm hi), diffSingle_of_inc_erase_sub hi hv.1.1.1⟩
    | inl hMb =>
      cases inc_or_comp M c with
      | inr hi => exact ⟨c, hc, ne_empty_of_inc (inc_symm hi), diffSingle_of_inc_erase_sub hi hv.1.2.1.1⟩
      | inl hMc =>
        exfalso
        have hsub_b : sub M b := hMb.resolve_right (fun hbM => by
          cases eq_or_ssub_of_sub hbM with
          | inl e =>
            cases hMc with
            | inl h => exact hv.1.2.2.1 (e ▸ h)
            | inr hcM =>
              cases eq_or_ssub_of_sub hcM with
              | inl ec => exact hv.1.2.2.2 (ec ▸ e ▸ sub_refl M)
              | inr hs => exact hMmin c hc (ne_empty_of_inc (inc_symm hv.1.2.2)) hs
          | inr hs => exact hMmin b hb (ne_empty_of_inc hv.1.2.2) hs)
        have hsub_c : sub M c := hMc.resolve_right (fun hcM => by
          cases eq_or_ssub_of_sub hcM with
          | inl e => exact hv.1.2.2.2 (e ▸ hsub_b)
          | inr hs => exact hMmin c hc (ne_empty_of_inc (inc_symm hv.1.2.2)) hs)
        have hssb : ssub M b := ⟨hsub_b, fun e => hv.1.2.2.1 (e ▸ hsub_c)⟩
        have hssc : ssub M c := ⟨hsub_c, fun e => hv.1.2.2.2 (e ▸ hsub_b)⟩
        cases inc_or_comp d M with
        | inr hdm => exact hfree M hM b hb c hc d hd ⟨⟨hssb, hssc, hv.1.2.2⟩, hdm, hv.2.2.1, hv.2.2.2⟩
        | inl hcdm =>
          cases hcdm with
          | inl hdM => exact hv.2.2.1.1 (sub_trans hdM hsub_b)
          | inr hMd => exact hv.2.1.2 (sub_trans (sub_erase_self M i) hMd)
  · -- sErase M i at top of V: a ⊂ sErase M i ⊂ M, impossible by minimality of M!
    exact False.elim (hMmin a ha (ne_empty_of_inc (inc_symm hv.2.1)) (ssub_trans hv.1.1 (ssub_erase hMi)))
  · -- sErase M i is isolated: M must be comparable to one of a, b, c, forcing it strictly below M!
    exfalso
    cases inc_or_comp M a with
    | inl h =>
      cases h with
      | inl hMa => exact hv.2.1.1 (sub_trans (sub_erase_self M i) hMa)
      | inr haM =>
        cases eq_or_ssub_of_sub haM with
        | inl e => exact hv.2.1.1 (e ▸ sub_erase_self M i)
        | inr hs => exact hMmin a ha (ne_empty_of_inc (inc_symm hv.2.1)) hs
    | inr hMa =>
      cases inc_or_comp M b with
      | inl h =>
        cases h with
        | inl hMb => exact hv.2.2.1.1 (sub_trans (sub_erase_self M i) hMb)
        | inr hbM =>
          cases eq_or_ssub_of_sub hbM with
          | inl e => exact hv.2.2.1.1 (e ▸ sub_erase_self M i)
          | inr hs => exact hMmin b hb (ne_empty_of_inc hv.1.2.2) hs
      | inr hMb =>
        cases inc_or_comp M c with
        | inl h =>
          cases h with
          | inl hMc => exact hv.2.2.2.1 (sub_trans (sub_erase_self M i) hMc)
          | inr hcM =>
            cases eq_or_ssub_of_sub hcM with
            | inl e => exact hv.2.2.2.1 (e ▸ sub_erase_self M i)
            | inr hs => exact hMmin c hc (ne_empty_of_inc (inc_symm hv.1.2.2)) hs
        | inr hMc =>
          exact hfree a ha b hb c hc M hM ⟨hv.1, hMa, hMb, hMc⟩

-- Existence of a maximal antichain extending any antichain in F
theorem extend_to_max_antichain {n : Nat} {F A0 : List (SetN n)}
    (hnd0 : A0.Nodup) (hsub0 : ∀ x ∈ A0, x ∈ F) (hanti0 : IsAntichain A0) :
    ∃ A, IsMaxAntichain F A ∧ (∀ x ∈ A0, x ∈ A) := by
  suffices h : ∀ k : Nat, ∀ B : List (SetN n),
      B.Nodup → (∀ x ∈ B, x ∈ F) → IsAntichain B → F.length - B.length ≤ k →
      ∃ A, IsMaxAntichain F A ∧ (∀ x ∈ B, x ∈ A) by
    exact h (F.length - A0.length) A0 hnd0 hsub0 hanti0 (Nat.le_refl _)
  intro k; induction k with
  | zero =>
    intro B hndB hsubB hantiB hle
    refine ⟨B, ⟨hndB, hsubB, hantiB, fun x hx => ?_⟩, fun x h => h⟩
    by_cases hcp : ∃ a ∈ B, comp x a
    · exact hcp
    · exfalso
      have hxB : x ∉ B := fun hm => hcp ⟨x, hm, comp_refl x⟩
      have hlen : (x :: B).length ≤ F.length :=
        length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hxB, hndB⟩)
          (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hsubB y))
      simp only [List.length_cons] at hlen; omega
  | succ k ih =>
    intro B hndB hsubB hantiB hle
    by_cases hmax : ∀ x ∈ F, ∃ a ∈ B, comp x a
    · exact ⟨B, ⟨hndB, hsubB, hantiB, hmax⟩, fun x h => h⟩
    · have hex : ∃ x ∈ F, ∀ a ∈ B, inc x a := by
        by_cases hh : ∃ x ∈ F, ∀ a ∈ B, inc x a
        · exact hh
        · exfalso; apply hmax; intro x hx
          by_cases hc : ∃ a ∈ B, comp x a
          · exact hc
          · exfalso; apply hh; refine ⟨x, hx, fun a ha => ?_⟩
            cases inc_or_comp x a with
            | inl h => exact False.elim (hc ⟨a, ha, h⟩)
            | inr hi => exact hi
      obtain ⟨x, hxF, hxinc⟩ := hex
      have hxB : x ∉ B := fun hm => inc_ne (hxinc x hm) rfl
      have hnd' : (x :: B).Nodup := List.nodup_cons.mpr ⟨hxB, hndB⟩
      have hsub' : ∀ y ∈ x :: B, y ∈ F := fun y hy =>
        (List.mem_cons.mp hy).elim (fun e => e ▸ hxF) (hsubB y)
      have hanti' : IsAntichain (x :: B) := by
        intro y hy z hz hne
        rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
        · exact False.elim (hne rfl)
        · exact hxinc z hz'
        · exact inc_symm (hxinc y hy')
        · exact hantiB y hy' z hz' hne
      have hlen' : (x :: B).length ≤ F.length := length_le_of_subset_nodup hnd' hsub'
      simp only [List.length_cons] at hlen'
      obtain ⟨A, hAmax, hBA⟩ := ih (x :: B) hnd' hsub' hanti' (by simp only [List.length_cons]; omega)
      exact ⟨A, hAmax, fun y hy => hBA y (List.mem_cons_of_mem x hy)⟩

-- Existence of a maximal antichain A of size >= 3 minimizing |upperOf F A|
theorem exists_min_upper_antichain {n : Nat} {F : List (SetN n)} (hno_a3 : ¬ IsA3Free F) :
    ∃ A, IsMaxAntichain F A ∧ 3 ≤ A.length ∧
      ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length := by
  have hex3 : ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, inc a b ∧ inc b c ∧ inc a c := by
    by_cases hh : ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, inc a b ∧ inc b c ∧ inc a c
    · exact hh
    · exfalso; apply hno_a3; intro a ha b hb c hc h
      exact hh ⟨a, ha, b, hb, c, hc, h⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := hex3
  have hnd0 : [a, b, c].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton c⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with rfl | hm'
      · exact inc_ne hab rfl
      · rcases List.mem_cons.mp hm' with rfl | h'; exact inc_ne hac rfl; cases h'
    · intro hm; rcases List.mem_cons.mp hm with rfl | h'; exact inc_ne hbc rfl; cases h'
  have hsub0 : ∀ x ∈ [a, b, c], x ∈ F := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h1
    · exact ha
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hb
      · rcases List.mem_cons.mp h2 with rfl | h3; exact hc; cases h3
  have hanti0 : IsAntichain [a, b, c] := by
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hy with rfl | hy1
    · exact False.elim (hne rfl)
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact hab
      · rcases List.mem_cons.mp hy2 with rfl | h; exact hac; cases h
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact inc_symm hab
      · rcases List.mem_cons.mp hx2 with rfl | h; exact inc_symm hac; cases h
    · rcases List.mem_cons.mp hx1 with rfl | hx2 <;> rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact False.elim (hne rfl)
      · rcases List.mem_cons.mp hy2 with rfl | h; exact hbc; cases h
      · rcases List.mem_cons.mp hx2 with rfl | h; exact inc_symm hbc; cases h
      · rcases List.mem_cons.mp hx2 with rfl | h <;> rcases List.mem_cons.mp hy2 with rfl | h'
        · exact False.elim (hne rfl)
        · cases h'
        · cases h
        · cases h
  obtain ⟨A0, hA0m, h0A⟩ := extend_to_max_antichain hnd0 hsub0 hanti0
  have hA0_len : 3 ≤ A0.length := length_le_of_subset_nodup hnd0 h0A
  -- Descend on (upperOf F A).length!
  suffices hdesc : ∀ k : Nat, ∀ A, IsMaxAntichain F A → 3 ≤ A.length → (upperOf F A).length ≤ k →
      ∃ A', IsMaxAntichain F A' ∧ 3 ≤ A'.length ∧
        ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A').length ≤ (upperOf F B).length by
    exact hdesc (upperOf F A0).length A0 hA0m hA0_len (Nat.le_refl _)
  intro k; induction k with
  | zero =>
    intro A hAm hAl hle
    exact ⟨A, hAm, hAl, fun _ _ _ => by omega⟩
  | succ k ih =>
    intro A hAm hAl hle
    by_cases hopt : ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length
    · exact ⟨A, hAm, hAl, hopt⟩
    · have hex : ∃ B, IsMaxAntichain F B ∧ 3 ≤ B.length ∧ (upperOf F B).length < (upperOf F A).length := by
        by_cases hh : ∃ B, IsMaxAntichain F B ∧ 3 ≤ B.length ∧ (upperOf F B).length < (upperOf F A).length
        · exact hh
        · exfalso; apply hopt; intro B hBm hBl
          by_cases hlt : (upperOf F B).length < (upperOf F A).length
          · exact False.elim (hh ⟨B, hBm, hBl, hlt⟩)
          · omega
      obtain ⟨B, hBm, hBl, hlt⟩ := hex
      exact ih B hBm hBl (by omega)

-- Lemma antichain (Ivan-Jaffe Lemma 3): any antichain C in A ∪ U of size >= 3 lies in A!
theorem lemma_antichain {n : Nat} {F A C : List (SetN n)}
    (hFnd : F.Nodup)
    (hAm : IsMaxAntichain F A) (hAl : 3 ≤ A.length)
    (hAmin : ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length)
    (hCnd : C.Nodup) (hCsub : ∀ x ∈ C, x ∈ A ∨ x ∈ upperOf F A)
    (hCanti : IsAntichain C) (hCl : 3 ≤ C.length) :
    ∀ x ∈ C, x ∈ A := by
  have _ := hAl
  intro x0 hx0
  by_cases hmem : x0 ∈ A
  · exact hmem
  · exfalso
    have hx0_U : x0 ∈ upperOf F A := (hCsub x0 hx0).resolve_left hmem
    -- Extend C to a maximal antichain C* inside A ++ upperOf F A
    let AU := A ++ upperOf F A
    have hCsub_AU : ∀ x ∈ C, x ∈ AU := fun x hx =>
      match hCsub x hx with
      | Or.inl h => List.mem_append_left _ h
      | Or.inr h => List.mem_append_right _ h
    obtain ⟨Cs, hCsm, hCCs⟩ := extend_to_max_antichain (F := AU) hCnd hCsub_AU hCanti
    have hCs_len : 3 ≤ Cs.length := Nat.le_trans hCl (length_le_of_subset_nodup hCnd hCCs)
    -- Every a ∈ A is a subset of some c ∈ Cs (since if c ⊂ a for c ∈ Cs, either c ∈ A contradicts anti, or c ∈ U contradicts A anti!).
    have hA_below_Cs : ∀ a ∈ A, ∃ c ∈ Cs, sub a c := by
      intro a ha
      obtain ⟨c, hcCs, hcomp⟩ := hCsm.2.2.2 a (List.mem_append_left _ ha)
      cases hcomp with
      | inl hac => exact ⟨c, hcCs, hac⟩
      | inr hca =>
        rcases List.mem_append.mp (hCsm.2.1 c hcCs) with hcA | hcU
        · by_cases heq : c = a
          · exact ⟨c, hcCs, heq ▸ sub_refl a⟩
          · exact False.elim ((hAm.2.2.1 c hcA a ha heq).1 hca)
        · obtain ⟨a', ha', hsa'⟩ := of_decide_eq_true (List.mem_filter.mp hcU).2
          have hss := ssub_of_ssub_of_sub hsa' hca
          have hne : a' ≠ a := fun e => hss.2 (e ▸ rfl)
          exact False.elim ((hAm.2.2.1 a' ha' a ha hne).1 hss.1)
    -- Show Cs is maximal in F!
    have hCs_sub_F : ∀ y ∈ Cs, y ∈ F := fun y hy => by
      rcases List.mem_append.mp (hCsm.2.1 y hy) with h1 | h2
      · exact hAm.2.1 y h1
      · exact (List.mem_filter.mp h2).1
    have hCs_max_F : IsMaxAntichain F Cs := by
      refine ⟨hCsm.1, hCs_sub_F, hCsm.2.2.1, fun y hyF => ?_⟩
      by_cases hyAU : y ∈ AU
      · exact hCsm.2.2.2 y hyAU
      · obtain ⟨a, haA, hcomp⟩ := hAm.2.2.2 y hyF
        cases hcomp with
        | inr hay =>
          exfalso; apply hyAU; apply List.mem_append_right
          refine List.mem_filter.mpr ⟨hyF, decide_eq_true ?_⟩
          cases eq_or_ssub_of_sub hay with
          | inl e => exfalso; exact hyAU (List.mem_append_left _ (e ▸ haA))
          | inr hs => exact ⟨a, haA, hs⟩
        | inl hya =>
          obtain ⟨c, hcCs, hac⟩ := hA_below_Cs a haA
          exact ⟨c, hcCs, Or.inl (sub_trans hya hac)⟩
    -- Show upperOf F Cs ⊆ upperOf F A and x0 ∈ upperOf F A \ upperOf F Cs!
    have hU_sub : ∀ y ∈ upperOf F Cs, y ∈ upperOf F A := by
      intro y hy
      have ⟨hyF, hd⟩ := List.mem_filter.mp hy
      obtain ⟨c, hcCs, hcy⟩ := of_decide_eq_true hd
      refine List.mem_filter.mpr ⟨hyF, decide_eq_true ?_⟩
      rcases List.mem_append.mp (hCsm.2.1 c hcCs) with hcA | hcU
      · exact ⟨c, hcA, hcy⟩
      · obtain ⟨a, haA, hac⟩ := of_decide_eq_true (List.mem_filter.mp hcU).2
        exact ⟨a, haA, ssub_trans hac hcy⟩
    have hx0_not : x0 ∉ upperOf F Cs := by
      intro hm
      obtain ⟨c, hcCs, hcx0⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
      exact (hCsm.2.2.1 c hcCs x0 (hCCs x0 hx0) hcx0.2).1 hcx0.1
    have hlt : (upperOf F Cs).length < (upperOf F A).length := by
      have hle := length_le_of_subset_nodup (nodup_filter_ok _ hFnd) (l2 := (upperOf F A).erase x0)
        (fun y hy => List.mem_erase_of_ne (fun e => hx0_not (show x0 ∈ upperOf F Cs by rw [← e]; exact hy)) |>.mpr (hU_sub y hy))
      have hpe := length_erase_pos hx0_U
      exact Nat.lt_of_le_of_lt hle (by rw [← hpe]; exact Nat.lt_succ_self _)
    have hge := hAmin Cs hCs_max_F hCs_len
    exact Nat.not_lt_of_ge hge hlt

-- Corollary of lemma_antichain: upperOf F A is A3-free!
theorem upper_a3Free {n : Nat} {F A : List (SetN n)}
    (hFnd : F.Nodup)
    (hAm : IsMaxAntichain F A) (hAl : 3 ≤ A.length)
    (hAmin : ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length) :
    IsA3Free (upperOf F A) := by
  intro x hx y hy z hz ⟨hxy, hyz, hxz⟩
  have hnd : [x, y, z].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton z⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with rfl | h1
      · exact inc_ne hxy rfl
      · rcases List.mem_cons.mp h1 with rfl | h2; exact inc_ne hxz rfl; cases h2
    · intro hm; rcases List.mem_cons.mp hm with rfl | h1; exact inc_ne hyz rfl; cases h1
  have hsub : ∀ w ∈ [x, y, z], w ∈ A ∨ w ∈ upperOf F A := fun w hw => by
    right; rcases List.mem_cons.mp hw with rfl | h1
    · exact hx
    · rcases List.mem_cons.mp h1 with rfl | h2; exact hy; rcases List.mem_cons.mp h2 with rfl | h3; exact hz; cases h3
  have hanti : IsAntichain [x, y, z] := by
    intro u hu v hv hne
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    · exact False.elim (hne rfl)
    · rcases List.mem_cons.mp hv1 with rfl | hv2; exact hxy; rcases List.mem_cons.mp hv2 with rfl | h; exact hxz; cases h
    · rcases List.mem_cons.mp hu1 with rfl | hu2; exact inc_symm hxy; rcases List.mem_cons.mp hu2 with rfl | h; exact inc_symm hxz; cases h
    · rcases List.mem_cons.mp hu1 with rfl | hu2 <;> rcases List.mem_cons.mp hv1 with rfl | hv2
      · exact False.elim (hne rfl)
      · rcases List.mem_cons.mp hv2 with rfl | h; exact hyz; cases h
      · rcases List.mem_cons.mp hu2 with rfl | h; exact inc_symm hyz; cases h
      · rcases List.mem_cons.mp hu2 with rfl | h <;> rcases List.mem_cons.mp hv2 with rfl | h'
        · exact False.elim (hne rfl)
        · cases h'
        · cases h
        · cases h
  have hxA := lemma_antichain hFnd hAm hAl hAmin hnd hsub hanti (by simp) x (List.mem_cons_self ..)
  obtain ⟨a, haA, hax⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have hne : a ≠ x := fun e => hax.2 (e ▸ rfl)
  exact (hAm.2.2.1 a haA x hxA hne).1 hax.1

-- Lemma size-3 (Ivan-Jaffe Lemma 4): in an inseparable Vhat-saturated family,
-- no W in F \ {empty} is below two distinct elements of an antichain of size >= 3!
theorem lemma_size3 {n : Nat} {F B : List (SetN n)} (hsat : VHatSat F)
    (hinsep : IsInseparable F)
    (hBm : IsMaxAntichain F B) (hBl : 3 ≤ B.length)
    {W : SetN n} (hW : W ∈ F) (hWne : W ≠ sEmpty n)
    {b1 b2 : SetN n} (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hbne : b1 ≠ b2)
    (h1 : sub W b1) (h2 : sub W b2) : False := by
  have ⟨_, hfree, _⟩ := hsat
  -- First, W is below ALL b ∈ B!
  have hW_all : ∀ b ∈ B, sub W b := by
    intro b hb
    by_cases he1 : b = b1
    · exact he1 ▸ h1
    · by_cases he2 : b = b2
      · exact he2 ▸ h2
      · cases inc_or_comp W b with
        | inl hc =>
          cases hc with
          | inl hWb => exact hWb
          | inr hbW => exact False.elim ((hBm.2.2.1 b hb b1 hb1 he1).1 (sub_trans hbW h1))
        | inr hi =>
          have hss1 : ssub W b1 := ⟨h1, fun e => (hBm.2.2.1 b1 hb1 b2 hb2 hbne).1 (e ▸ h2)⟩
          have hss2 : ssub W b2 := ⟨h2, fun e => (hBm.2.2.1 b1 hb1 b2 hb2 hbne).2 (e ▸ h1)⟩
          exact False.elim (hfree W hW b1 (hBm.2.1 b1 hb1) b2 (hBm.2.1 b2 hb2) b (hBm.2.1 b hb)
            ⟨⟨hss1, hss2, hBm.2.2.1 b1 hb1 b2 hb2 hbne⟩, inc_symm hi,
             inc_symm (hBm.2.2.1 b1 hb1 b hb (Ne.symm he1)),
             inc_symm (hBm.2.2.1 b2 hb2 b hb (Ne.symm he2))⟩)
  -- Define L = union of all nonempty X ∈ F below every b ∈ B!
  let Lfam := F.filter (fun X => decide (X ≠ sEmpty n ∧ ∀ b ∈ B, sub X b))
  let L : SetN n := fun k => Lfam.any (fun X => X k)
  have hWL : W ∈ Lfam := List.mem_filter.mpr ⟨hW, decide_eq_true ⟨hWne, hW_all⟩⟩
  have hL_ne : L ≠ sEmpty n := by
    obtain ⟨k, _, hk⟩ := ssub_exists (show ssub (sEmpty n) W from ⟨sub_empty W, hWne.symm⟩)
    apply ne_empty_of_true (i := k)
    simp only [L, List.any_eq_true]
    exact ⟨W, hWL, hk⟩
  have hL_sub_B : ∀ b ∈ B, sub L b := by
    intro b hb k hk
    simp only [L, List.any_eq_true] at hk
    obtain ⟨X, hXL, hXk⟩ := hk
    exact (of_decide_eq_true (List.mem_filter.mp hXL).2).2 b hb k hXk
  have hL_full : L ≠ sFull n := by
    have hb1_ne_full : b1 ≠ sFull n := ne_full_of_inc (hBm.2.2.1 b1 hb1 b2 hb2 hbne)
    obtain ⟨k, hk, _⟩ := ssub_exists (show ssub b1 (sFull n) from ⟨sub_full b1, hb1_ne_full⟩)
    apply ne_full_of_false (i := k)
    cases hLk : L k
    · rfl
    · have := hL_sub_B b1 hb1 k hLk; rw [hk] at this; cases this
  -- Show L is a separator of F!
  apply hinsep L
  refine ⟨hL_ne, hL_full, fun S hSF => ?_⟩
  obtain ⟨b, hbB, hSb⟩ := hBm.2.2.2 S hSF
  cases hSb with
  | inr hbS => exact Or.inl (sub_trans (hL_sub_B b hbB) hbS)
  | inl hSb' =>
    by_cases hSempty : S = sEmpty n
    · exact Or.inr (hSempty ▸ sub_empty L)
    · by_cases hSall : ∀ b' ∈ B, sub S b'
      · right; intro k hk
        simp only [L, List.any_eq_true]
        exact ⟨S, List.mem_filter.mpr ⟨hSF, decide_eq_true ⟨hSempty, hSall⟩⟩, hk⟩
      · -- S is strictly below b and incomparable to all other elements of B!
        cases inc_or_comp L S with
        | inl hc => exact hc
        | inr hi =>
          exfalso
          obtain ⟨k, hLk, hSk⟩ := not_sub_exists hi.1
          simp only [L, List.any_eq_true] at hLk
          obtain ⟨X, hXL, hXk⟩ := hLk
          have ⟨hXF, hXd⟩ := List.mem_filter.mp hXL
          have ⟨_, hXall⟩ := of_decide_eq_true hXd
          -- Pick two distinct elements b', b'' ∈ B \ {b}!
          have hBer_len : 2 ≤ (B.erase b).length := by
            have := length_erase_pos hbB; omega
          cases hBer : B.erase b with
          | nil => rw [hBer] at hBer_len; simp at hBer_len
          | cons u us =>
            cases us with
            | nil => rw [hBer] at hBer_len; simp at hBer_len
            | cons v vs =>
              have huB : u ∈ B := List.mem_of_mem_erase (hBer ▸ List.mem_cons_self ..)
              have hvB : v ∈ B := List.mem_of_mem_erase (hBer ▸ List.mem_cons_of_mem u (List.mem_cons_self ..))
              have hnd_er := nodup_erase_ok b hBm.1
              rw [hBer] at hnd_er
              have huv : u ≠ v := fun e => (List.nodup_cons.mp hnd_er).1 (e ▸ List.mem_cons_self ..)
              have hub : u ≠ b := ne_of_mem_erase_nd hBm.1 (hBer ▸ List.mem_cons_self ..)
              have hvb : v ≠ b := ne_of_mem_erase_nd hBm.1 (hBer ▸ List.mem_cons_of_mem u (List.mem_cons_self ..))
              have hXS : inc X S := by
                constructor
                · intro hs; have := hs k hXk; rw [hSk] at this; cases this
                · intro hs
                  have hSb'_all : ∀ b' ∈ B, sub S b' := fun b' hb' => sub_trans hs (hXall b' hb')
                  exact hSall hSb'_all
              have hSu : inc S u := by
                constructor
                · intro hs
                  have hne_u : u ≠ b := hub
                  -- S ⊂ u and S ⊂ b => wait, use lemma_size3? No, just pick b' ∉ {b} with ¬ sub S b'!
                  -- Since ¬ hSall, there is b' ∈ B with ¬ sub S b'!
                  -- Wait: if S ⊂ u AND S ⊂ b, then S would satisfy hS_all below (using S instead of W)!
                  -- Actually, we can just check directly: S ⊄ b' for at least one b' ∈ B; if S ⊂ u and S ⊂ b,
                  -- then {S, u, b, b'} is a Vhat in F!
                  have hex_nb : ∃ b' ∈ B, ¬ sub S b' := by
                    by_cases hh : ∃ b' ∈ B, ¬ sub S b'
                    · exact hh
                    · exfalso; apply hSall; intro b' hb'
                      by_cases h' : sub S b'; exact h'; exact False.elim (hh ⟨b', hb', h'⟩)
                  obtain ⟨b', hb', hnb'⟩ := hex_nb
                  have hneb : b' ≠ b := fun e => hnb' (e ▸ hSb')
                  have hneu : b' ≠ u := fun e => hnb' (e ▸ hs)
                  have hss_b : ssub S b := ⟨hSb', fun e => (hBm.2.2.1 b hbB u huB hub.symm).1 (e ▸ hs)⟩
                  have hss_u : ssub S u := ⟨hs, fun e => (hBm.2.2.1 u huB b hbB hub).1 (e ▸ hSb')⟩
                  have hinc_b'S : inc b' S := ⟨fun h1 => (hBm.2.2.1 b' hb' b hbB hneb).1 (sub_trans h1 hSb'), hnb'⟩
                  exact False.elim (hfree S hSF b (hBm.2.1 b hbB) u (hBm.2.1 u huB) b' (hBm.2.1 b' hb')
                    ⟨⟨hss_b, hss_u, hBm.2.2.1 b hbB u huB hub.symm⟩, hinc_b'S,
                     hBm.2.2.1 b' hb' b hbB hneb, hBm.2.2.1 b' hb' u huB hneu⟩)
                · intro hs; exact (hBm.2.2.1 u huB b hbB hub).1 (sub_trans hs hSb')
              have hSv : inc S v := by
                constructor
                · intro hs
                  have hex_nb : ∃ b' ∈ B, ¬ sub S b' := by
                    by_cases hh : ∃ b' ∈ B, ¬ sub S b'
                    · exact hh
                    · exfalso; apply hSall; intro b' hb'
                      by_cases h' : sub S b'; exact h'; exact False.elim (hh ⟨b', hb', h'⟩)
                  obtain ⟨b', hb', hnb'⟩ := hex_nb
                  have hneb : b' ≠ b := fun e => hnb' (e ▸ hSb')
                  have hnev : b' ≠ v := fun e => hnb' (e ▸ hs)
                  have hss_b : ssub S b := ⟨hSb', fun e => (hBm.2.2.1 b hbB v hvB hvb.symm).1 (e ▸ hs)⟩
                  have hss_v : ssub S v := ⟨hs, fun e => (hBm.2.2.1 v hvB b hbB hvb).1 (e ▸ hSb')⟩
                  have hinc_b'S : inc b' S := ⟨fun h1 => (hBm.2.2.1 b' hb' b hbB hneb).1 (sub_trans h1 hSb'), hnb'⟩
                  exact False.elim (hfree S hSF b (hBm.2.1 b hbB) v (hBm.2.1 v hvB) b' (hBm.2.1 b' hb')
                    ⟨⟨hss_b, hss_v, hBm.2.2.1 b hbB v hvB hvb.symm⟩, hinc_b'S,
                     hBm.2.2.1 b' hb' b hbB hneb, hBm.2.2.1 b' hb' v hvB hnev⟩)
                · intro hs; exact (hBm.2.2.1 v hvB b hbB hvb).1 (sub_trans hs hSb')
              have hss_u : ssub X u := ⟨hXall u huB, fun e => (hBm.2.2.1 u huB b hbB hub).1 (e ▸ hXall b hbB)⟩
              have hss_v : ssub X v := ⟨hXall v hvB, fun e => (hBm.2.2.1 v hvB b hbB hvb).1 (e ▸ hXall b hbB)⟩
              exact hfree X hXF u (hBm.2.1 u huB) v (hBm.2.1 v hvB) S hSF
                ⟨⟨hss_u, hss_v, hBm.2.2.1 u huB v hvB huv⟩, inc_symm hXS, hSu, hSv⟩

-- Lemma forest (Ivan-Jaffe Lemma 5): each T_A is a rooted tree, and for W ∈ T_A \ {A}, U_W is A3-free!
theorem lemma_forest_tree {n : Nat} {F A : List (SetN n)} (hsat : VHatSat F)
    (hinsep : IsInseparable F) (hAm : IsMaxAntichain F A) (hAl : 3 ≤ A.length)
    {a0 : SetN n} (ha0 : a0 ∈ A) :
    ∀ X ∈ lowerTree F a0, ∀ Y ∈ lowerTree F a0, ∀ Z ∈ lowerTree F a0,
      sub X Y → sub X Z → comp Y Z := by
  intro X hX Y hY Z hZ hXY hXZ
  cases inc_or_comp Y Z with
  | inl hc => exact hc
  | inr hi =>
    exfalso
    have ⟨hXF, hXd⟩ := List.mem_filter.mp hX
    have ⟨hXne, hXa0⟩ := of_decide_eq_true hXd
    have ⟨hYF, hYd⟩ := List.mem_filter.mp hY
    have ⟨hYne, hYa0⟩ := of_decide_eq_true hYd
    have ⟨hZF, hZd⟩ := List.mem_filter.mp hZ
    have ⟨hZne, hZa0⟩ := of_decide_eq_true hZd
    -- Pick a' ∈ A with a' ≠ a0
    have hex_a' : ∃ a' ∈ A, a' ≠ a0 := by
      have hlen := length_erase_pos ha0
      cases h : A.erase a0 with
      | nil => rw [h] at hlen; simp at hlen; omega
      | cons a' _ => exact ⟨a', List.mem_of_mem_erase (h ▸ List.mem_cons_self ..), ne_of_mem_erase_nd hAm.1 (h ▸ List.mem_cons_self ..)⟩
    obtain ⟨a', ha', hne⟩ := hex_a'
    have hnot_sub : ∀ W ∈ F, W ≠ sEmpty n → sub W a0 → inc a' W := by
      intro W hWF hWne hWa0
      constructor
      · intro hs; exact (hAm.2.2.1 a' ha' a0 ha0 hne).1 (sub_trans hs hWa0)
      · intro hs; exact lemma_size3 hsat hinsep hAm hAl hWF hWne ha0 ha' hne.symm hWa0 hs
    have hssY : ssub X Y := ⟨hXY, fun e => hi.1 (e ▸ hXZ)⟩
    have hssZ : ssub X Z := ⟨hXZ, fun e => hi.2 (e ▸ hXY)⟩
    exact hsat.2.1 X hXF Y hYF Z hZF a' (hAm.2.1 a' ha')
      ⟨⟨hssY, hssZ, hi⟩, hnot_sub X hXF hXne hXa0, hnot_sub Y hYF hYne hYa0, hnot_sub Z hZF hZne hZa0⟩

theorem lemma_forest_upper_a3Free {n : Nat} {F A : List (SetN n)} (hsat : VHatSat F)
    (hinsep : IsInseparable F) (hAm : IsMaxAntichain F A) (hAl : 3 ≤ A.length)
    (hAmin : ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length)
    {a0 : SetN n} (ha0 : a0 ∈ A)
    {W : SetN n} (hW : W ∈ lowerTree F a0) (hWne : W ≠ a0) :
    IsA3Free (F.filter (fun X => decide (ssub W X))) := by
  have ⟨hWF, hWd⟩ := List.mem_filter.mp hW
  have ⟨hW_ne_e, hW_sub_a0⟩ := of_decide_eq_true hWd
  have htree := lemma_forest_tree hsat hinsep hAm hAl ha0
  have h_in_TA_or_U : ∀ X ∈ F, ssub W X → X ∈ lowerTree F a0 ∨ X ∈ upperOf F A := by
    intro X hXF hWX
    by_cases hXU : X ∈ upperOf F A
    · exact Or.inr hXU
    · left
      obtain ⟨a', ha', hcomp⟩ := hAm.2.2.2 X hXF
      cases hcomp with
      | inr haX =>
        cases eq_or_ssub_of_sub haX with
        | inl e =>
          have : a' = a0 := by
            by_cases h : a' = a0; exact h
            exact False.elim (lemma_size3 hsat hinsep hAm hAl hWF hW_ne_e ha0 ha' (Ne.symm h) hW_sub_a0 (e ▸ hWX.1))
          subst this
          obtain ⟨k, _, hk⟩ := ssub_exists (show ssub (sEmpty n) W from ⟨sub_empty W, hW_ne_e.symm⟩)
          exact List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨ne_empty_of_true (i := k) (hWX.1 k hk), e.symm ▸ sub_refl a'⟩⟩
        | inr hs => exact False.elim (hXU (List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨a', ha', hs⟩⟩))
      | inl hXa' =>
        have haeq : a' = a0 := by
          by_cases h : a' = a0; exact h
          exact False.elim (lemma_size3 hsat hinsep hAm hAl hWF hW_ne_e ha0 ha' (Ne.symm h) hW_sub_a0 (sub_trans hWX.1 hXa'))
        subst haeq
        refine List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨?_, hXa'⟩⟩
        intro he; rw [he] at hWX; exact hW_ne_e (sub_antisymm hWX.1 (sub_empty W))
  intro y1 hy1 y2 hy2 y3 hy3 ⟨h12, h23, h13⟩
  have ⟨hy1F, hW1⟩ := List.mem_filter.mp hy1
  have ⟨hy2F, hW2⟩ := List.mem_filter.mp hy2
  have ⟨hy3F, hW3⟩ := List.mem_filter.mp hy3
  have h1 := of_decide_eq_true hW1
  have h2 := of_decide_eq_true hW2
  have h3 := of_decide_eq_true hW3
  have hnot_both_TA : ∀ u v, u ∈ lowerTree F a0 → v ∈ lowerTree F a0 → ssub W u → ssub W v → inc u v → False :=
    fun u v hu hv hWu hWv huv =>
      match htree W hW u hu v hv hWu.1 hWv.1 with
      | Or.inl h => huv.1 h
      | Or.inr h => huv.2 h
  have hnot_one_TA_two_U : ∀ u v w, u ∈ lowerTree F a0 → v ∈ upperOf F A → w ∈ upperOf F A →
      inc u v → inc u w → inc v w → False := by
    intro u v w hu hv hw huv huw hvw
    have hua0 : sub u a0 := (of_decide_eq_true (List.mem_filter.mp hu).2).2
    have hva0 : inc a0 v := by
      constructor
      · intro hs; exact huv.1 (sub_trans hua0 hs)
      · intro hs; obtain ⟨a', ha', hss⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
        have := ssub_of_ssub_of_sub hss hs
        exact (hAm.2.2.1 a' ha' a0 ha0 (fun e => this.2 (e ▸ rfl))).1 this.1
    have hwa0 : inc a0 w := by
      constructor
      · intro hs; exact huw.1 (sub_trans hua0 hs)
      · intro hs; obtain ⟨a', ha', hss⟩ := of_decide_eq_true (List.mem_filter.mp hw).2
        have := ssub_of_ssub_of_sub hss hs
        exact (hAm.2.2.1 a' ha' a0 ha0 (fun e => this.2 (e ▸ rfl))).1 this.1
    have hnd3 : [a0, v, w].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton w⟩⟩
      · intro hm; rcases List.mem_cons.mp hm with rfl | h'
        · exact inc_ne hva0 rfl
        · rcases List.mem_cons.mp h' with rfl | h''; exact inc_ne hwa0 rfl; cases h''
      · intro hm; rcases List.mem_cons.mp hm with rfl | h'; exact inc_ne hvw rfl; cases h'
    have hsub3 : ∀ x ∈ [a0, v, w], x ∈ A ∨ x ∈ upperOf F A := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h'
      · exact Or.inl ha0
      · rcases List.mem_cons.mp h' with rfl | h''; exact Or.inr hv; rcases List.mem_cons.mp h'' with rfl | h'''; exact Or.inr hw; cases h'''
    have hanti3 : IsAntichain [a0, v, w] := by
      intro p hp q hq hne
      rcases List.mem_cons.mp hp with rfl | hp1 <;> rcases List.mem_cons.mp hq with rfl | hq1
      · exact False.elim (hne rfl)
      · rcases List.mem_cons.mp hq1 with rfl | hq2; exact hva0; rcases List.mem_cons.mp hq2 with rfl | h; exact hwa0; cases h
      · rcases List.mem_cons.mp hp1 with rfl | hp2; exact inc_symm hva0; rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hwa0; cases h
      · rcases List.mem_cons.mp hp1 with rfl | hp2 <;> rcases List.mem_cons.mp hq1 with rfl | hq2
        · exact False.elim (hne rfl)
        · rcases List.mem_cons.mp hq2 with rfl | h; exact hvw; cases h
        · rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hvw; cases h
        · rcases List.mem_cons.mp hp2 with rfl | h <;> rcases List.mem_cons.mp hq2 with rfl | h'
          · exact False.elim (hne rfl)
          · cases h'
          · cases h
          · cases h
    have hvA := lemma_antichain hsat.1 hAm hAl hAmin hnd3 hsub3 hanti3 (by simp) v (List.mem_cons_of_mem a0 (List.mem_cons_self ..))
    obtain ⟨a', ha', hss⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
    exact (hAm.2.2.1 a' ha' v hvA (fun e => hss.2 (e ▸ rfl))).1 hss.1
  rcases h_in_TA_or_U y1 hy1F h1 with c1 | c1 <;> rcases h_in_TA_or_U y2 hy2F h2 with c2 | c2 <;> rcases h_in_TA_or_U y3 hy3F h3 with c3 | c3
  · exact hnot_both_TA y1 y2 c1 c2 h1 h2 h12
  · exact hnot_both_TA y1 y2 c1 c2 h1 h2 h12
  · exact hnot_both_TA y1 y3 c1 c3 h1 h3 h13
  · exact hnot_one_TA_two_U y1 y2 y3 c1 c2 c3 h12 h13 h23
  · exact hnot_both_TA y2 y3 c2 c3 h2 h3 h23
  · exact hnot_one_TA_two_U y2 y1 y3 c2 c1 c3 (inc_symm h12) h23 h13
  · exact hnot_one_TA_two_U y3 y1 y2 c3 c1 c2 (inc_symm h13) (inc_symm h23) h12
  · exact upper_a3Free hsat.1 hAm hAl hAmin y1 c1 y2 c2 y3 c3 ⟨h12, h23, h13⟩

-- Disjointness of lowerTree F a1 and lowerTree F a2 for distinct a1, a2 ∈ A
theorem lowerTree_disj {n : Nat} {F A : List (SetN n)} (hsat : VHatSat F)
    (hinsep : IsInseparable F) (hAm : IsMaxAntichain F A) (hAl : 3 ≤ A.length)
    {a1 a2 : SetN n} (h1 : a1 ∈ A) (h2 : a2 ∈ A) (hne : a1 ≠ a2)
    {X : SetN n} (hm1 : X ∈ lowerTree F a1) (hm2 : X ∈ lowerTree F a2) : False := by
  have ⟨hXF, hd1⟩ := List.mem_filter.mp hm1
  have ⟨hXne, hXa1⟩ := of_decide_eq_true hd1
  have hXa2 := (of_decide_eq_true (List.mem_filter.mp hm2).2).2
  exact lemma_size3 hsat hinsep hAm hAl hXF hXne h1 h2 hne hXa1 hXa2

-- LowerTree disjoint from upperOf F A
theorem lowerTree_disj_upper {n : Nat} {F A : List (SetN n)}
    (hAm : IsMaxAntichain F A) {a0 : SetN n} (ha0 : a0 ∈ A)
    {X : SetN n} (hm : X ∈ lowerTree F a0) (hu : X ∈ upperOf F A) : False := by
  have hXa0 := (of_decide_eq_true (List.mem_filter.mp hm).2).2
  obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hu).2
  have hss := ssub_of_ssub_of_sub hs hXa0
  exact (hAm.2.2.1 a' ha' a0 ha0 (fun e => hss.2 (e ▸ rfl))).1 hss.1

-- Clean package capturing the unified Case I / Case II (N ≠ [n]) configuration!
structure InsepCfg {n : Nat} (F : List (SetN n)) where
  A : List (SetN n)
  Abar : SetN n
  Y : SetN n
  CX : List (SetN n)
  CY : List (SetN n)
  hAm : IsMaxAntichain F A
  hAl : 3 ≤ A.length
  hAmin : ∀ B, IsMaxAntichain F B → 3 ≤ B.length → (upperOf F A).length ≤ (upperOf F B).length
  hAbar : Abar ∈ A
  hY_U : Y ∈ upperOf F A
  hY_inc_Abar : inc Y Abar
  hA'_sub_Y : ∀ a ∈ A, a ≠ Abar → ssub a Y
  hCX_nd : CX.Nodup
  hCX_sub : ∀ x ∈ CX, x = Abar ∨ x ∈ upperOf F A
  hCX_chain : IsChain CX
  hAbar_CX : Abar ∈ CX
  hFull_CX : sFull n ∈ CX
  hCX_max : ∀ x ∈ CX, ∀ z ∈ CX, ssub x z →
    (∀ y ∈ CX, sub x y → sub y z → y = x ∨ y = z) →
    ∀ w ∈ F, sub x w → sub w z → w = x ∨ w = z
  hCY_nd : CY.Nodup
  hCY_sub : ∀ x ∈ CY, x ∈ upperOf F A
  hCY_chain : IsChain CY
  hY_CY : Y ∈ CY
  hCY_ge_Y : ∀ x ∈ CY, sub Y x
  hCX_CY_disj : ∀ x ∈ CX, x ∉ CY
  hU_cov : ∀ x ∈ upperOf F A, x ∈ CX ∨ x ∈ CY
  -- For convenience, also require every x ∈ CX satisfies sub Abar x
  hCX_ge_Abar : ∀ x ∈ CX, sub Abar x

-- Strengthened Lemma count1:
-- Every i with Abar i = false gets a witness P_i in
--   (CX.erase Abar) ++ (A.erase Abar).flatMap (fun a => (lowerTree F a).erase a)
-- with P_i \ X_k = {i} for the unique covering step (X_k, X_{k+1}) in CX with i ∈ X_{k+1} \ X_k.
theorem lemma_count1_strong {n : Nat} {F : List (SetN n)}
    (hsat : VHatSat F) (C : InsepCfg F) :
    (n - sCard C.Abar) + (1 + (C.A.erase C.Abar).length) ≤
      (F.filter (fun X => decide (X ≠ sEmpty n ∧ X ∉ lowerTree F C.Abar))).length := by
  have ⟨_, hfree, hmax⟩ := hsat
  have hCX_F : ∀ x ∈ C.CX, x ∈ F := fun x hx => by
    cases C.hCX_sub x hx with
    | inl e => exact e ▸ C.hAm.2.1 C.Abar C.hAbar
    | inr hu => exact (List.mem_filter.mp hu).1
  -- Build a covering chain in CX from sFull n down to Abar (all steps covered in F by hCX_max!).
  have hCX_step : ∀ x ∈ C.CX, x ≠ C.Abar →
      ∃ b ∈ C.CX, ssub b x ∧ ∀ D ∈ F, sub b D → sub D x → D = b ∨ D = x := by
    intro x hx hne
    have hss : ssub C.Abar x := ⟨C.hCX_ge_Abar x hx, hne.symm⟩
    obtain ⟨b, hb, _, hbx, hcov⟩ := exists_covered_by C.hAbar_CX hss
    refine ⟨b, hb, hbx, fun D hDF hbD hDx => C.hCX_max b hb x hx hbx (fun y hy hby hyx => hcov y hy hby hyx) D hDF hbD hDx⟩
  -- Build step lookup (X_k, X_{k+1}, lv) on CX:
  have hCX_cov : ∀ x ∈ C.CX, (∃ b ∈ C.CX, ssub b x) →
      ∃ b ∈ C.CX, ssub b x ∧ ∀ D ∈ F, sub b D → sub D x → D = b ∨ D = x := by
    intro x hx ⟨e, he, hex⟩
    have hne : x ≠ C.Abar := fun eq => by
      subst eq; exact (ssub_of_sub_of_ssub (C.hCX_ge_Abar e he) hex).2 rfl
    exact hCX_step x hx hne
  -- Helper: classify every Z ∈ F \ {empty} into lowerTree Abar, CX.erase Abar, CY, or lowerTree a (a ≠ Abar).
  have hclassify : ∀ Z ∈ F, Z ≠ sEmpty n →
      Z ∈ lowerTree F C.Abar ∨ Z ∈ C.CX.erase C.Abar ∨ Z ∈ C.CY ∨
      ∃ a ∈ C.A.erase C.Abar, Z ∈ lowerTree F a := by
    intro Z hZF hZne
    by_cases hZU : Z ∈ upperOf F C.A
    · cases C.hU_cov Z hZU with
      | inl hc =>
        have hne : Z ≠ C.Abar := fun e => lowerTree_disj_upper C.hAm C.hAbar
          (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, e ▸ sub_refl _⟩⟩) hZU
        exact Or.inr (Or.inl (List.mem_erase_of_ne hne |>.mpr hc))
      | inr hy => exact Or.inr (Or.inr (Or.inl hy))
    · obtain ⟨a, haA, hcomp⟩ := C.hAm.2.2.2 Z hZF
      cases hcomp with
      | inr haZ =>
        cases eq_or_ssub_of_sub haZ with
        | inl e =>
          by_cases he : a = C.Abar
          · left; exact List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, e ▸ he ▸ sub_refl _⟩⟩
          · right; right; right
            refine ⟨a, List.mem_erase_of_ne he |>.mpr haA,
              List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, e ▸ sub_refl _⟩⟩⟩
        | inr hs => exact False.elim (hZU (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨a, haA, hs⟩⟩))
      | inl hZa =>
        by_cases he : a = C.Abar
        · left; exact List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, he ▸ hZa⟩⟩
        · right; right; right
          refine ⟨a, List.mem_erase_of_ne he |>.mpr haA,
            List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, hZa⟩⟩⟩
  -- Key claim for each covering step (Xk, Xk1) in CX and i ∈ Xk1 \ Xk:
  -- either sInsert Xk i = Xk1 (in CX.erase Abar), or ∃ S ∈ lowerTree F a (a ≠ Abar), S ≠ a ∧ diffSingle S Xk i!
  have hstep_wit : ∀ Xk Xk1 : SetN n, Xk ∈ C.CX → Xk1 ∈ C.CX → ssub Xk Xk1 →
      (∀ D ∈ F, sub Xk D → sub D Xk1 → D = Xk ∨ D = Xk1) →
      ∀ i : Fin n, Xk1 i = true → Xk i = false →
        ∃ P ∈ F, P ≠ sEmpty n ∧ diffSingle P Xk i ∧
          (P = Xk1 ∨ ∃ a ∈ C.A.erase C.Abar, P ∈ (lowerTree F a).erase a) := by
    intro Xk Xk1 hXk hXk1 hss hcov i hXk1i hXki
    cases gap_eq_single_or_two hss.1 hXki hXk1i with
    | inl heq =>
      refine ⟨Xk1, hCX_F Xk1 hXk1, ne_empty_of_true hXk1i,
        ⟨hXk1i, hXki, fun k hk hne => ?_⟩, Or.inl rfl⟩
      have := congrFun heq k; simp [sInsert, hne] at this; rw [hk] at this; exact this.symm
    | inr h2 =>
      have hW_not : sInsert Xk i ∉ F := by
        intro hm
        have s1 := ssub_insert hXki
        have s2 := ssub_insert_of_ssub_ne hss.1 hXki hXk1i h2
        cases hcov _ hm s1.1 s2.1 with
        | inl e => exact s1.2 e.symm
        | inr e => exact s2.2 e
      -- Helper: any Z ∈ F incomparable to sInsert Xk i cannot be in lowerTree Abar or CX!
      have hnot_in_Lbar_or_CX : ∀ Z ∈ F, Z ≠ sEmpty n → inc Z (sInsert Xk i) →
          Z ∈ C.CY ∨ ∃ a ∈ C.A.erase C.Abar, Z ∈ lowerTree F a := by
        intro Z hZF hZne hinc
        rcases hclassify Z hZF hZne with hL | hX | hY | hLa
        · exfalso
          have hZa := (of_decide_eq_true (List.mem_filter.mp hL).2).2
          exact hinc.1 (sub_trans hZa (sub_trans (C.hCX_ge_Abar Xk hXk) (sub_insert_self Xk i)))
        · exfalso
          have hZC : Z ∈ C.CX := List.mem_of_mem_erase hX
          cases C.hCX_chain Xk hXk Z hZC with
          | inl hXkZ =>
            cases eq_or_ssub_of_sub hXkZ with
            | inl e => exact hinc.1 (e ▸ sub_insert_self Xk i)
            | inr s1 =>
              cases C.hCX_chain Xk1 hXk1 Z hZC with
              | inl hXk1Z => exact hinc.2 (sub_trans (sub_insert_of_sub hss.1 hXk1i) hXk1Z)
              | inr hZXk1 =>
                cases hcov Z hZF s1.1 hZXk1 with
                | inl e => exact s1.2 e.symm
                | inr e => exact hinc.2 (e ▸ sub_insert_of_sub hss.1 hXk1i)
          | inr hZXk => exact hinc.1 (sub_trans hZXk (sub_insert_self Xk i))
        · exact Or.inl hY
        · exact Or.inr hLa
      -- Helper: no Z ∈ F incomparable to sInsert Xk i can satisfy sub Xk Z and Z ∉ C.CY!
      have hsub_Xk_imp_CY : ∀ Z ∈ F, inc Z (sInsert Xk i) → sub Xk Z → Z ∈ C.CY := by
        intro Z hZF hinc hXkZ
        have hZne : Z ≠ sEmpty n := ne_empty_of_inc hinc
        cases hnot_in_Lbar_or_CX Z hZF hZne hinc with
        | inl hY => exact hY
        | inr hLa =>
          exfalso
          obtain ⟨a, ha_er, hZa⟩ := hLa
          have hZa_sub : sub Z a := (of_decide_eq_true (List.mem_filter.mp hZa).2).2
          have hAbar_a : sub C.Abar a := sub_trans (C.hCX_ge_Abar Xk hXk) (sub_trans hXkZ hZa_sub)
          exact (C.hAm.2.2.1 C.Abar C.hAbar a (List.mem_of_mem_erase ha_er) (Ne.symm (ne_of_mem_erase_nd C.hAm.1 ha_er))).1 hAbar_a
      -- Helper: no T ∈ F can be incomparable to BOTH sInsert Xk i AND some R ∈ C.CY!
      have hno_T_inc_CY : ∀ R ∈ C.CY, ∀ T ∈ F, inc T (sInsert Xk i) → inc T R → False := by
        intro R hRCY T hTF hTW hTR
        have hTne : T ≠ sEmpty n := ne_empty_of_inc hTW
        cases hnot_in_Lbar_or_CX T hTF hTne hTW with
        | inl hTCY =>
          cases C.hCY_chain T hTCY R hRCY with
          | inl h => exact hTR.1 h
          | inr h => exact hTR.2 h
        | inr hLa =>
          obtain ⟨a, ha_er, hTa⟩ := hLa
          have hTa_sub := (of_decide_eq_true (List.mem_filter.mp hTa).2).2
          have haY := (C.hA'_sub_Y a (List.mem_of_mem_erase ha_er) (ne_of_mem_erase_nd C.hAm.1 ha_er)).1
          have hYR := C.hCY_ge_Y R hRCY
          exact hTR.1 (sub_trans hTa_sub (sub_trans haY hYR))
      rcases vhat_of_add hfree hmax hW_not with ⟨R, hRF, S, hSF, T, hTF, hv⟩ | ⟨S, hSF, R, hRF, T, hTF, hv⟩ | ⟨T, hTF, R, hRF, S, hSF, hv⟩
      · -- Case 1: sInsert Xk i at bottom of V -> R, S, T all > Xk (or T incomparable to Xk -> impossible),
        -- giving 3-antichain in upperOf F A!
        exfalso
        have hR_U : R ∈ upperOf F C.A := by
          have hAbar_R : ssub C.Abar R := ssub_of_sub_of_ssub (sub_trans (C.hCX_ge_Abar Xk hXk) (sub_insert_self Xk i)) hv.1.1
          exact List.mem_filter.mpr ⟨hRF, decide_eq_true ⟨C.Abar, C.hAbar, hAbar_R⟩⟩
        have hS_U : S ∈ upperOf F C.A := by
          have hAbar_S : ssub C.Abar S := ssub_of_sub_of_ssub (sub_trans (C.hCX_ge_Abar Xk hXk) (sub_insert_self Xk i)) hv.1.2.1
          exact List.mem_filter.mpr ⟨hSF, decide_eq_true ⟨C.Abar, C.hAbar, hAbar_S⟩⟩
        have hT_comp_Xk : comp Xk T := by
          cases inc_or_comp Xk T with
          | inl hc => exact hc
          | inr hi =>
            exfalso
            exact hfree Xk (hCX_F Xk hXk) R hRF S hSF T hTF
              ⟨⟨ssub_of_sub_of_ssub (sub_insert_self Xk i) hv.1.1,
                ssub_of_sub_of_ssub (sub_insert_self Xk i) hv.1.2.1, hv.1.2.2⟩,
               inc_symm hi, hv.2.2.1, hv.2.2.2⟩
        cases hT_comp_Xk with
        | inr hTXk => exact hv.2.1.1 (sub_trans hTXk (sub_insert_self Xk i))
        | inl hXkT =>
          have hssT : ssub C.Abar T := ssub_of_sub_of_ssub (C.hCX_ge_Abar Xk hXk)
            ⟨hXkT, fun e => hv.2.1.1 (e ▸ sub_insert_self Xk i)⟩
          have hT_U : T ∈ upperOf F C.A := List.mem_filter.mpr ⟨hTF, decide_eq_true ⟨C.Abar, C.hAbar, hssT⟩⟩
          exact upper_a3Free hsat.1 C.hAm C.hAl C.hAmin R hR_U S hS_U T hT_U
            ⟨hv.1.2.2, inc_symm hv.2.2.2, inc_symm hv.2.2.1⟩
      · -- Case 3: sInsert Xk i at top of V: S ⊂ sInsert Xk i, S ⊂ R, R || sInsert Xk i, T || {S, R, sInsert Xk i}!
        cases inc_or_comp Xk S with
        | inr hi =>
          -- STRENGTHENED CASE 3: R must be in lowerTree a (a ≠ Abar), so S ∈ (lowerTree a).erase a!
          have hd : diffSingle S Xk i := diffSingle_of_inc_sub_insert (inc_symm hi) hv.1.1.1
          have hSne : S ≠ sEmpty n := ne_empty_of_true hd.1
          have hR_loc := hnot_in_Lbar_or_CX R hRF (ne_empty_of_inc (inc_symm hv.1.2.2)) (inc_symm hv.1.2.2)
          have hR_a : ∃ a ∈ C.A.erase C.Abar, R ∈ lowerTree F a := by
            cases hR_loc with
            | inl hRCY => exact False.elim (hno_T_inc_CY R hRCY T hTF hv.2.2.1 hv.2.2.2)
            | inr h => exact h
          obtain ⟨a, ha_er, hRa⟩ := hR_a
          have hRa_sub : sub R a := (of_decide_eq_true (List.mem_filter.mp hRa).2).2
          have hSa_ss : ssub S a := ssub_of_ssub_of_sub hv.1.2.1 hRa_sub
          have hS_in : S ∈ (lowerTree F a).erase a :=
            List.mem_erase_of_ne hSa_ss.2 |>.mpr (List.mem_filter.mpr ⟨hSF, decide_eq_true ⟨hSne, hSa_ss.1⟩⟩)
          exact ⟨S, hSF, hSne, hd, Or.inr ⟨a, ha_er, hS_in⟩⟩
        | inl hcomp =>
          exfalso
          have hSXk : sub S Xk := by
            cases hcomp with
            | inr h => exact h
            | inl hXkS =>
              have h1 := sCard_lt_of_ssub hv.1.1
              have h2' := sCard_le_of_sub hXkS
              have h3 := sCard_insert hXki
              cases eq_or_ssub_of_sub hXkS with
              | inl e => exact e ▸ sub_refl Xk
              | inr hs => have := sCard_lt_of_ssub hs; omega
          cases eq_or_ssub_of_sub hSXk with
          | inl e =>
            have hRCY := hsub_Xk_imp_CY R hRF (inc_symm hv.1.2.2) (e ▸ hv.1.2.1.1)
            exact hno_T_inc_CY R hRCY T hTF hv.2.2.1 hv.2.2.2
          | inr hSssXk =>
            have hXkR : sub Xk R := by
              cases inc_or_comp Xk R with
              | inl hc =>
                cases hc with
                | inl h => exact h
                | inr h => exact False.elim (hv.1.2.2.2 (sub_trans h (sub_insert_self Xk i)))
              | inr hi =>
                exfalso
                have hTXk : inc T Xk := by
                  constructor
                  · intro h; exact hv.2.2.1.1 (sub_trans h (sub_insert_self Xk i))
                  · intro h; exact hv.2.1.2 (sub_trans hSssXk.1 h)
                exact hfree S hSF Xk (hCX_F Xk hXk) R hRF T hTF
                  ⟨⟨hSssXk, hv.1.2.1, hi⟩, hv.2.1, hTXk, hv.2.2.2⟩
            have hRCY := hsub_Xk_imp_CY R hRF (inc_symm hv.1.2.2) hXkR
            exact hno_T_inc_CY R hRCY T hTF hv.2.2.1 hv.2.2.2
      · -- Case 2: sInsert Xk i is the isolated point!
        exfalso
        have hinc_T : inc (sInsert Xk i) T := hv.2.1
        have hinc_R : inc (sInsert Xk i) R := hv.2.2.1
        have hinc_S : inc (sInsert Xk i) S := hv.2.2.2
        have hnot_both : sub Xk R → sub Xk S → False := by
          intro hXkR hXkS
          have hRCY := hsub_Xk_imp_CY R hRF (inc_symm hinc_R) hXkR
          have hSCY := hsub_Xk_imp_CY S hSF (inc_symm hinc_S) hXkS
          cases C.hCY_chain R hRCY S hSCY with
          | inl h => exact hv.1.2.2.1 h
          | inr h => exact hv.1.2.2.2 h
        have hsome : sub Xk R ∨ sub Xk S := by
          cases inc_or_comp Xk T with
          | inl hc =>
            cases hc with
            | inl h => exact Or.inl (sub_trans h hv.1.1.1)
            | inr h => exact False.elim (hinc_T.2 (sub_trans h (sub_insert_self Xk i)))
          | inr hiT =>
            cases inc_or_comp Xk R with
            | inl hc =>
              cases hc with
              | inl h => exact Or.inl h
              | inr h => exact False.elim (hinc_R.2 (sub_trans h (sub_insert_self Xk i)))
            | inr hiR =>
              cases inc_or_comp Xk S with
              | inl hc =>
                cases hc with
                | inl h => exact Or.inr h
                | inr h => exact False.elim (hinc_S.2 (sub_trans h (sub_insert_self Xk i)))
              | inr hiS =>
                exact False.elim (hfree T hTF R hRF S hSF Xk (hCX_F Xk hXk)
                  ⟨hv.1, hiT, hiR, hiS⟩)
        cases hsome with
        | inl hXkR =>
          have hRCY := hsub_Xk_imp_CY R hRF (inc_symm hinc_R) hXkR
          have hS_inc_Xk : inc S Xk := by
            constructor
            · intro h; exact hinc_S.2 (sub_trans h (sub_insert_self Xk i))
            · intro h; exact hnot_both hXkR h
          exact hno_T_inc_CY R hRCY S hSF (inc_symm hinc_S) (inc_symm hv.1.2.2)
        | inr hXkS =>
          have hSCY := hsub_Xk_imp_CY S hSF (inc_symm hinc_S) hXkS
          exact hno_T_inc_CY S hSCY R hRF (inc_symm hinc_R) hv.1.2.2
  -- Build a clean strictly decreasing chain list for injection uniqueness!
  have hbuild_inj : ∀ (k : Nat) (x : SetN n), x ∈ C.CX → sCard x ≤ k →
      ∃ (P : Fin n → SetN n),
        (∀ i : Fin n, x i = true → C.Abar i = false →
          P i ∈ F ∧ P i ≠ sEmpty n ∧ P i ∉ lowerTree F C.Abar ∧
          (P i ∈ C.CX.erase C.Abar ∨ ∃ a ∈ C.A.erase C.Abar, P i ∈ (lowerTree F a).erase a) ∧
          ∃ Xk ∈ C.CX, diffSingle (P i) Xk i ∧ sub Xk x) ∧
        (∀ i j : Fin n, x i = true → C.Abar i = false → x j = true → C.Abar j = false →
          P i = P j → i = j) := by
    intro k; induction k with
    | zero =>
      intro x _ hle
      refine ⟨fun _ => x, fun i hi _ => ?_, fun i _ hi => ?_⟩
      · have := sCard_pos_of_true hi; omega
      · have := sCard_pos_of_true hi; omega
    | succ k ih =>
      intro x hx hle
      by_cases heq : x = C.Abar
      · exact ⟨fun _ => x, fun i hi hA => (by rw [heq, hA] at hi; cases hi),
          fun i _ hi hA => (by rw [heq, hA] at hi; cases hi)⟩
      · obtain ⟨b, hb, hbx, hcov⟩ := hCX_step x hx heq
        have hlt := sCard_lt_of_ssub hbx
        obtain ⟨Pb, hPb_spec, hPb_inj⟩ := ih b hb (by omega)
        have hgap : ∀ i : Fin n, x i = true → b i = false →
            ∃ P ∈ F, P ≠ sEmpty n ∧ diffSingle P b i ∧
              (P = x ∨ ∃ a ∈ C.A.erase C.Abar, P ∈ (lowerTree F a).erase a) :=
          hstep_wit b x hb hx hbx hcov
        let Pfn : Fin n → SetN n := fun i =>
          if h : x i = true ∧ b i = false then Classical.choose (hgap i h.1 h.2) else Pb i
        have hspec_g : ∀ i (h : x i = true ∧ b i = false),
            Pfn i ∈ F ∧ Pfn i ≠ sEmpty n ∧ diffSingle (Pfn i) b i ∧
            (Pfn i = x ∨ ∃ a ∈ C.A.erase C.Abar, Pfn i ∈ (lowerTree F a).erase a) := by
          intro i h; simp only [Pfn, dite_eq_left h]; exact Classical.choose_spec (hgap i h.1 h.2)
        have hx_ne_Abar : x ≠ C.Abar := heq
        refine ⟨Pfn, fun i hxi hAi => ?_, fun i j hxi hAi hxj hAj heqP => ?_⟩
        · by_cases hbi : b i = false
          · have ⟨hPF, hPne, hPd, hPloc⟩ := hspec_g i ⟨hxi, hbi⟩
            have hP_not_Lbar : Pfn i ∉ lowerTree F C.Abar := by
              intro hm
              have hPa := (of_decide_eq_true (List.mem_filter.mp hm).2).2
              have hbi' := C.hCX_ge_Abar b hb i (hPa i hPd.1)
              rw [hbi] at hbi'; cases hbi'
            have hPloc' : Pfn i ∈ C.CX.erase C.Abar ∨ ∃ a ∈ C.A.erase C.Abar, Pfn i ∈ (lowerTree F a).erase a := by
              cases hPloc with
              | inl e => left; rw [e]; exact List.mem_erase_of_ne hx_ne_Abar |>.mpr hx
              | inr h => exact Or.inr h
            exact ⟨hPF, hPne, hP_not_Lbar, hPloc', b, hb, hPd, hbx.1⟩
          · have hbt : b i = true := by cases hv : b i <;> simp_all
            have hnot : ¬ (x i = true ∧ b i = false) := fun ⟨_, hf⟩ => hbi hf
            simp only [Pfn, dite_eq_right hnot]
            obtain ⟨h1, h2, h3, h4, Xk, hXk, hdk, hXkb⟩ := hPb_spec i hbt hAi
            exact ⟨h1, h2, h3, h4, Xk, hXk, hdk, sub_trans hXkb hbx.1⟩
        · by_cases hbi : b i = false <;> by_cases hbj : b j = false
          · have di := (hspec_g i ⟨hxi, hbi⟩).2.2.1
            have dj := (hspec_g j ⟨hxj, hbj⟩).2.2.1
            rw [heqP] at di; exact diffSingle_inj di dj
          · exfalso
            have hbt : b j = true := by cases hv : b j <;> simp_all
            have hnot : ¬ (x j = true ∧ b j = false) := fun ⟨_, hf⟩ => hbj hf
            have di := (hspec_g i ⟨hxi, hbi⟩).2.2.1
            have hPj_eq : Pfn j = Pb j := dite_eq_right hnot
            obtain ⟨_, _, _, _, Xk, _, hdk, hXkb⟩ := hPb_spec j hbt hAj
            have hPi_i : Pb j i = true := by rw [← hPj_eq, ← heqP]; exact di.1
            have hbi' := hXkb i (by
              by_cases hij : i = j
              · rw [hij, hbt] at hbi; cases hbi
              · exact hdk.2.2 i hPi_i hij)
            rw [hbi] at hbi'; cases hbi'
          · exfalso
            have hbt : b i = true := by cases hv : b i <;> simp_all
            have hnot : ¬ (x i = true ∧ b i = false) := fun ⟨_, hf⟩ => hbi hf
            have dj := (hspec_g j ⟨hxj, hbj⟩).2.2.1
            have hPi_eq : Pfn i = Pb i := dite_eq_right hnot
            obtain ⟨_, _, _, _, Xk, _, hdk, hXkb⟩ := hPb_spec i hbt hAi
            have hPj_j : Pb i j = true := by rw [← hPi_eq, heqP]; exact dj.1
            have hbj' := hXkb j (by
              by_cases hji : j = i
              · rw [hji, hbt] at hbj; cases hbj
              · exact hdk.2.2 j hPj_j hji)
            rw [hbj] at hbj'; cases hbj'
          · have hbi' : b i = true := by cases hv : b i <;> simp_all
            have hbj' : b j = true := by cases hv : b j <;> simp_all
            have hni : ¬ (x i = true ∧ b i = false) := fun ⟨_, hf⟩ => hbi hf
            have hnj : ¬ (x j = true ∧ b j = false) := fun ⟨_, hf⟩ => hbj hf
            have hPi_eq : Pfn i = Pb i := dite_eq_right hni
            have hPj_eq : Pfn j = Pb j := dite_eq_right hnj
            exact hPb_inj i j hbi' hAi hbj' hAj (by rw [← hPi_eq, ← hPj_eq]; exact heqP)
  obtain ⟨P, hP_spec, hP_inj⟩ := hbuild_inj n (sFull n) C.hFull_CX (by rw [sCard_full]; exact Nat.le_refl _)
  let outs := (List.finRange n).filter (fun i => Bool.not (C.Abar i))
  have houts_nd : outs.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
  have houts_len : outs.length + sCard C.Abar = n := complList_length C.Abar
  have houts_mem : ∀ i ∈ outs, sFull n i = true ∧ C.Abar i = false := fun i hi =>
    ⟨rfl, by have := (List.mem_filter.mp hi).2; cases h : C.Abar i <;> simp_all⟩
  let outSets := C.Y :: C.A.erase C.Abar
  let target := F.filter (fun X => decide (X ≠ sEmpty n ∧ X ∉ lowerTree F C.Abar))
  -- outSets is Nodup, subset of target, and disjoint from P '' outs!
  have hY_ne_e : C.Y ≠ sEmpty n := ne_empty_of_inc C.hY_inc_Abar
  have hY_F : C.Y ∈ F := (List.mem_filter.mp C.hY_U).1
  have hY_not_L : C.Y ∉ lowerTree F C.Abar := fun hm => lowerTree_disj_upper C.hAm C.hAbar hm C.hY_U
  have hY_not_A : C.Y ∉ C.A.erase C.Abar := by
    intro hm
    have hYA := List.mem_of_mem_erase hm
    have hne := ne_of_mem_erase_nd C.hAm.1 hm
    have hss := C.hA'_sub_Y C.Y hYA hne
    exact hss.2 rfl
  have hout_nd : outSets.Nodup := List.nodup_cons.mpr ⟨hY_not_A, nodup_erase_ok C.Abar C.hAm.1⟩
  have hout_sub : ∀ X ∈ outSets, X ∈ target := by
    intro X hX
    cases List.mem_cons.mp hX with
    | inl e => subst e; exact List.mem_filter.mpr ⟨hY_F, decide_eq_true ⟨hY_ne_e, hY_not_L⟩⟩
    | inr hm =>
      have hXA := List.mem_of_mem_erase hm
      have hne := ne_of_mem_erase_nd C.hAm.1 hm
      have hXF := C.hAm.2.1 X hXA
      have hXne : X ≠ sEmpty n := ne_empty_of_inc (C.hAm.2.2.1 X hXA C.Abar C.hAbar hne)
      have hXnL : X ∉ lowerTree F C.Abar := fun h =>
        (C.hAm.2.2.1 X hXA C.Abar C.hAbar hne).1 (of_decide_eq_true (List.mem_filter.mp h).2).2
      exact List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨hXne, hXnL⟩⟩
  have hP_sub : ∀ i ∈ outs, P i ∈ target := by
    intro i hi
    have ⟨hf, ha⟩ := houts_mem i hi
    have ⟨h1, h2, h3, _, _⟩ := hP_spec i hf ha
    exact List.mem_filter.mpr ⟨h1, decide_eq_true ⟨h2, h3⟩⟩
  have hP_disj_out : ∀ i ∈ outs, P i ∉ outSets := by
    intro i hi hm
    have ⟨hf, ha⟩ := houts_mem i hi
    have ⟨_, _, _, hloc, _⟩ := hP_spec i hf ha
    cases hloc with
    | inl hCX =>
      have hPCX := List.mem_of_mem_erase hCX
      cases List.mem_cons.mp hm with
      | inl e => exact C.hCX_CY_disj (P i) hPCX (e ▸ C.hY_CY)
      | inr hA =>
        have hPA := List.mem_of_mem_erase hA
        have hne := ne_of_mem_erase_nd C.hAm.1 hA
        have hge := C.hCX_ge_Abar (P i) hPCX
        exact (C.hAm.2.2.1 C.Abar C.hAbar (P i) hPA (Ne.symm hne)).1 hge
    | inr hLa =>
      obtain ⟨a, ha_er, hPa⟩ := hLa
      have hPne_a := ne_of_mem_erase_nd (nodup_filter_ok _ hsat.1) hPa
      have hPLa := List.mem_of_mem_erase hPa
      have hPa_sub := (of_decide_eq_true (List.mem_filter.mp hPLa).2).2
      have haA := List.mem_of_mem_erase ha_er
      have ha_ne := ne_of_mem_erase_nd C.hAm.1 ha_er
      cases List.mem_cons.mp hm with
      | inl e =>
        have hss := C.hA'_sub_Y a haA ha_ne
        exact hss.2 (sub_antisymm hss.1 (e ▸ hPa_sub))
      | inr hA' =>
        have hPA := List.mem_of_mem_erase hA'
        by_cases he : P i = a
        · exact hPne_a he
        · exact (C.hAm.2.2.1 (P i) hPA a haA he).1 hPa_sub
  -- Combine P '' outs and outSets inside target!
  have hPmap_nd : (outs.map P).Nodup := by
    suffices h : ∀ l : List (Fin n), l.Nodup → (∀ i ∈ l, sFull n i = true ∧ C.Abar i = false) → (l.map P).Nodup from
      h outs houts_nd houts_mem
    intro l hl hm; induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨han, has⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_, ih has (fun i hi => hm i (List.mem_cons_of_mem a hi))⟩
      intro hmem
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
      have hj' := hm j (List.mem_cons_of_mem a hj)
      have ha' := hm a (List.mem_cons_self ..)
      exact han (hP_inj j a hj'.1 hj'.2 ha'.1 ha'.2 heq ▸ hj)
  have hcomb_nd : (outs.map P ++ outSets).Nodup :=
    nodup_append_disj hPmap_nd hout_nd (fun X hX => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hX; exact hP_disj_out i hi)
  have hcomb_sub : ∀ X ∈ outs.map P ++ outSets, X ∈ target := by
    intro X hX
    cases List.mem_append.mp hX with
    | inl h1 => obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1; exact hP_sub i hi
    | inr h2 => exact hout_sub X h2
  have hle := length_le_of_subset_nodup hcomb_nd hcomb_sub
  rw [List.length_append, List.length_map] at hle
  simp only [outSets, List.length_cons] at hle
  exact Nat.le_trans (by omega : (n - sCard C.Abar) + (1 + (C.A.erase C.Abar).length) ≤ outs.length + ((C.A.erase C.Abar).length + 1)) hle

-- Lemma count2 (Ivan-Jaffe Lemma 7): every non-minimal C in T_Abar has a covering child B in T_Abar
-- with gap witnesses Z_r in T_Abar!
theorem lemma_count2 {n : Nat} {F : List (SetN n)}
    (hsat : VHatSat F) (hinsep : IsInseparable F) (C : InsepCfg F) :
    ∀ X ∈ lowerTree F C.Abar, (∃ B ∈ lowerTree F C.Abar, ssub B X) →
      ∃ B ∈ lowerTree F C.Abar, IsCovStep (lowerTree F C.Abar) X B := by
  have ⟨_, hfree, hmax⟩ := hsat
  let T := lowerTree F C.Abar
  have htree := lemma_forest_tree hsat hinsep C.hAm C.hAl C.hAbar
  -- Helper: classify any Z ∈ F \ {empty} relative to (T, CX, CY, A')
  have hclass : ∀ Z ∈ F, Z ≠ sEmpty n →
      Z ∈ T ∨ Z ∈ C.CX.erase C.Abar ∨ Z ∈ C.CY ∨ ∃ a ∈ C.A.erase C.Abar, Z ∈ lowerTree F a := by
    intro Z hZF hZne
    by_cases hZU : Z ∈ upperOf F C.A
    · cases C.hU_cov Z hZU with
      | inl hc =>
        have hne : Z ≠ C.Abar := fun e => by
          subst e; exact lowerTree_disj_upper C.hAm C.hAbar
            (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, sub_refl _⟩⟩) hZU
        exact Or.inr (Or.inl (List.mem_erase_of_ne hne |>.mpr hc))
      | inr hy => exact Or.inr (Or.inr (Or.inl hy))
    · obtain ⟨a, haA, hcomp⟩ := C.hAm.2.2.2 Z hZF
      cases hcomp with
      | inr haZ =>
        cases eq_or_ssub_of_sub haZ with
        | inl e =>
          by_cases he : a = C.Abar
          · left; exact List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, e ▸ he ▸ sub_refl _⟩⟩
          · right; right; right
            refine ⟨a, List.mem_erase_of_ne he |>.mpr haA,
              List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, e ▸ sub_refl _⟩⟩⟩
        | inr hs => exact False.elim (hZU (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨a, haA, hs⟩⟩))
      | inl hZa =>
        by_cases he : a = C.Abar
        · left; exact List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, he ▸ hZa⟩⟩
        · right; right; right
          refine ⟨a, List.mem_erase_of_ne he |>.mpr haA,
            List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, hZa⟩⟩⟩
  intro X hXT ⟨E, hET, hEX⟩
  -- Suppose for contradiction NO child B covered by X works!
  by_cases hex : ∃ B ∈ T, IsCovStep T X B
  · exact hex
  · exfalso
    have ⟨hXF, hXd⟩ := List.mem_filter.mp hXT
    have ⟨hXne, hXa⟩ := of_decide_eq_true hXd
    -- Show: for EVERY B ∈ T covered by X, there exists B' ∈ T covered by X (B' ≠ B) and M ∈ C.CY
    -- with ssub B M and inc M B'!
    have hstep_jump : ∀ B ∈ T, ssub B X → (∀ D ∈ T, sub B D → sub D X → D = B ∨ D = X) →
        ∃ B' ∈ T, B' ≠ B ∧ ssub B' X ∧ (∀ D ∈ T, sub B' D → sub D X → D = B' ∨ D = X) ∧
          ∃ M ∈ C.CY, ssub B M ∧ inc M B' := by
      intro B hBT hBX hcovB
      have ⟨hBF, hBd⟩ := List.mem_filter.mp hBT
      have ⟨hBne, hBa⟩ := of_decide_eq_true hBd
      have hbad : ∃ i : Fin n, X i = true ∧ B i = false ∧ ∀ Z ∈ T, ¬ diffSingle Z B i := by
        by_cases hh : ∃ i : Fin n, X i = true ∧ B i = false ∧ ∀ Z ∈ T, ¬ diffSingle Z B i
        · exact hh
        · exfalso; apply hex
          refine ⟨B, hBT, hBX, hcovB, fun r hXr hBr => ?_⟩
          by_cases hw : ∃ Z ∈ T, diffSingle Z B r
          · exact hw
          · exact False.elim (hh ⟨r, hXr, hBr, fun Z hZ hd => hw ⟨Z, hZ, hd⟩⟩)
      obtain ⟨i, hXi, hBi, hnowit⟩ := hbad
      have h2 : ∃ j : Fin n, B j = false ∧ X j = true ∧ j ≠ i := by
        cases gap_eq_single_or_two hBX.1 hBi hXi with
        | inl heq =>
          exfalso
          exact hnowit X hXT ⟨hXi, hBi, fun k hXk hne => by
            have := congrFun heq k; simp [sInsert, hne] at this; rw [hXk] at this; exact this.symm⟩
        | inr h => exact h
      have hW_not_F : sInsert B i ∉ F := by
        intro hm
        have hWT : sInsert B i ∈ T :=
          List.mem_filter.mpr ⟨hm, decide_eq_true ⟨ne_empty_of_true (i := i) (by simp [sInsert]), sub_trans (sub_insert_of_sub hBX.1 hXi) hXa⟩⟩
        have s1 := ssub_insert hBi
        have s2 := ssub_insert_of_ssub_ne hBX.1 hBi hXi h2
        cases hcovB _ hWT s1.1 s2.1 with
        | inl e => exact s1.2 e.symm
        | inr e => exact s2.2 e
      have hUB_a3 : IsA3Free (F.filter (fun Z => decide (ssub B Z))) :=
        lemma_forest_upper_a3Free hsat hinsep C.hAm C.hAl C.hAmin C.hAbar hBT (ssub_of_ssub_of_sub hBX hXa).2
      -- Helper: any Z ∈ F with ssub B Z and inc Z (sInsert B i) and inc Z X lies in C.CY!
      have h_in_CY : ∀ Z ∈ F, ssub B Z → inc Z X → Z ∈ C.CY := by
        intro Z hZF hBZ hZX
        have hZne : Z ≠ sEmpty n := ne_empty_of_inc hZX
        rcases hclass Z hZF hZne with hZT | hZCX | hZCY | ⟨a, ha_er, hZa⟩
        · exfalso
          cases htree B hBT Z hZT X hXT hBZ.1 hBX.1 with
          | inl h => exact hZX.1 h
          | inr h => exact hZX.2 h
        · exfalso
          have hZC : Z ∈ C.CX := List.mem_of_mem_erase hZCX
          exact hZX.2 (sub_trans hXa (C.hCX_ge_Abar Z hZC))
        · exact hZCY
        · exfalso
          have hZa_sub := (of_decide_eq_true (List.mem_filter.mp hZa).2).2
          exact lemma_size3 hsat hinsep C.hAm C.hAl hBF hBne C.hAbar (List.mem_of_mem_erase ha_er)
            (Ne.symm (ne_of_mem_erase_nd C.hAm.1 ha_er)) hBa (sub_trans hBZ.1 hZa_sub)
      -- Helper: any Z ∈ F with ssub B Z and inc Z (sInsert B i) satisfies inc Z X!
      have h_inc_X : ∀ Z ∈ F, ssub B Z → inc Z (sInsert B i) → inc Z X := by
        intro Z hZF hBZ hZW
        have hZne : Z ≠ sEmpty n := ne_empty_of_inc hZW
        constructor
        · intro hZX
          have hZT : Z ∈ T := List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨hZne, sub_trans hZX hXa⟩⟩
          cases hcovB Z hZT hBZ.1 hZX with
          | inl e => exact hBZ.2 e.symm
          | inr e => exact hZW.2 (e ▸ sub_insert_of_sub hBX.1 hXi)
        · intro hXZ; exact hZW.2 (sub_trans (sub_insert_of_sub hBX.1 hXi) hXZ)
      rcases vhat_of_add hfree hmax hW_not_F with ⟨R, hRF, S, hSF, Q, hQF, hv⟩ | ⟨R, hRF, Q, hQF, S, hSF, hv⟩ | ⟨R, hRF, S, hSF, Q, hQF, hv⟩
      · -- Case 1: sInsert B i at bottom of V => R, S, Q form A3 in U_B!
        exfalso
        have hBR : ssub B R := ssub_trans (ssub_insert hBi) hv.1.1
        have hBS : ssub B S := ssub_trans (ssub_insert hBi) hv.1.2.1
        have hBQ : ssub B Q := by
          cases inc_or_comp B Q with
          | inl hc =>
            cases hc with
            | inl h => exact ⟨h, fun e => hv.2.1.1 (e ▸ sub_insert_self B i)⟩
            | inr h => exact False.elim (hv.2.1.1 (sub_trans h (sub_insert_self B i)))
          | inr hi =>
            exact False.elim (hfree B hBF R hRF S hSF Q hQF
              ⟨⟨hBR, hBS, hv.1.2.2⟩, inc_symm hi, hv.2.2.1, hv.2.2.2⟩)
        exact hUB_a3 R (List.mem_filter.mpr ⟨hRF, decide_eq_true hBR⟩)
          S (List.mem_filter.mpr ⟨hSF, decide_eq_true hBS⟩)
          Q (List.mem_filter.mpr ⟨hQF, decide_eq_true hBQ⟩)
          ⟨hv.1.2.2, inc_symm hv.2.2.2, inc_symm hv.2.2.1⟩
      · -- Case 3: sInsert B i at top of V: R ⊂ sInsert B i, R ⊂ Q, Q || sInsert B i, S || {R, Q, sInsert B i}!
        have hR_sub_B : sub R B := by
          cases inc_or_comp R B with
          | inr hi =>
            exfalso
            have hRT : R ∈ T := List.mem_filter.mpr ⟨hRF, decide_eq_true ⟨ne_empty_of_inc hi, sub_trans hv.1.1.1 (sub_trans (sub_insert_of_sub hBX.1 hXi) hXa)⟩⟩
            exact hnowit R hRT (diffSingle_of_inc_sub_insert hi hv.1.1.1)
          | inl hc =>
            cases hc with
            | inl h => exact h
            | inr h =>
              have h1 := sCard_lt_of_ssub hv.1.1
              have h2' := sCard_le_of_sub h
              have h3 := sCard_insert hBi
              cases eq_or_ssub_of_sub h with
              | inl e => exact e ▸ sub_refl B
              | inr hs => have := sCard_lt_of_ssub hs; omega
        have hSB_inc : inc B S :=
          ⟨fun hBS => hv.2.1.2 (sub_trans hR_sub_B hBS),
           fun hSB => hv.2.2.1.1 (sub_trans hSB (sub_insert_self B i))⟩
        have hBQ : ssub B Q := by
          cases inc_or_comp B Q with
          | inl hc =>
            cases hc with
            | inl h => exact ⟨h, fun e => hv.1.2.2.2 (e ▸ sub_insert_self B i)⟩
            | inr h => exact False.elim (hv.1.2.2.2 (sub_trans h (sub_insert_self B i)))
          | inr hi =>
            exfalso
            by_cases hRB : R = B
            · exact hi.1 (hRB ▸ hv.1.2.1.1)
            · exact hfree R hRF B hBF Q hQF S hSF
                ⟨⟨⟨hR_sub_B, hRB⟩, hv.1.2.1, hi⟩, hv.2.1, inc_symm hSB_inc, hv.2.2.2⟩
        have hQX : inc Q X := h_inc_X Q hQF hBQ (inc_symm hv.1.2.2)
        have hQCY : Q ∈ C.CY := h_in_CY Q hQF hBQ hQX
        have hSX : ssub S X := by
          cases inc_or_comp S X with
          | inl hc =>
            cases hc with
            | inl h => exact ⟨h, fun e => hv.2.2.1.2 (e ▸ sub_insert_of_sub hBX.1 hXi)⟩
            | inr h => exact False.elim (hv.2.2.1.2 (sub_trans (sub_insert_of_sub hBX.1 hXi) h))
          | inr hi =>
            exact False.elim (hfree B hBF X hXF Q hQF S hSF
              ⟨⟨hBX, hBQ, inc_symm hQX⟩, inc_symm hSB_inc, hi, hv.2.2.2⟩)
        have hST : S ∈ T := List.mem_filter.mpr ⟨hSF, decide_eq_true ⟨ne_empty_of_inc hv.2.1, sub_trans hSX.1 hXa⟩⟩
        obtain ⟨B', hB'T, hSB', hB'X, hcovB'⟩ := exists_covered_by hST hSX
        have hB'ne : B' ≠ B := fun e => hSB_inc.2 (e ▸ hSB')
        have hQB' : inc Q B' :=
          ⟨fun h => hQX.1 (sub_trans h hB'X.1), fun h => hv.2.2.2.1 (sub_trans hSB' h)⟩
        exact ⟨B', hB'T, hB'ne, hB'X, hcovB', Q, hQCY, hBQ, hQB'⟩
      · -- Case 2: sInsert B i is isolated point; {R, S, Q} is a V incomparable to sInsert B i!
        have hcomp_R_or_S : sub B S ∨ sub B Q := by
          cases inc_or_comp B S with
          | inl hc =>
            cases hc with
            | inl h => exact Or.inl h
            | inr h => exact False.elim (hv.2.2.1.2 (sub_trans h (sub_insert_self B i)))
          | inr hiS =>
            cases inc_or_comp B Q with
            | inl hc =>
              cases hc with
              | inl h => exact Or.inr h
              | inr h => exact False.elim (hv.2.2.2.2 (sub_trans h (sub_insert_self B i)))
            | inr hiQ =>
              exfalso
              have hBR : inc B R := by
                cases inc_or_comp B R with
                | inr hiR => exact hiR
                | inl hcR =>
                  cases hcR with
                  | inl h => exact False.elim (hiS.1 (sub_trans h hv.1.1.1))
                  | inr h => exact False.elim (hv.2.1.2 (sub_trans h (sub_insert_self B i)))
              exact hfree R hRF S hSF Q hQF B hBF
                ⟨hv.1, hBR, hiS, hiQ⟩
        have hnot_both : sub B S → sub B Q → False := by
          intro hBS hBQ
          have hssS : ssub B S := ⟨hBS, fun e => hv.2.2.1.2 (e ▸ sub_insert_self B i)⟩
          have hssQ : ssub B Q := ⟨hBQ, fun e => hv.2.2.2.2 (e ▸ sub_insert_self B i)⟩
          have hSX := h_inc_X S hSF hssS (inc_symm hv.2.2.1)
          have hQX := h_inc_X Q hQF hssQ (inc_symm hv.2.2.2)
          exact hUB_a3 S (List.mem_filter.mpr ⟨hSF, decide_eq_true hssS⟩)
            Q (List.mem_filter.mpr ⟨hQF, decide_eq_true hssQ⟩)
            X (List.mem_filter.mpr ⟨hXF, decide_eq_true hBX⟩)
            ⟨hv.1.2.2, hQX, hSX⟩
        have hbranch : ∀ (U1 U2 : SetN n), U1 ∈ F → U2 ∈ F →
            sub B U1 → ¬ sub B U2 → inc U1 U2 →
            inc (sInsert B i) U1 → inc (sInsert B i) U2 →
            ∃ B' ∈ T, B' ≠ B ∧ ssub B' X ∧ (∀ D ∈ T, sub B' D → sub D X → D = B' ∨ D = X) ∧
              ∃ M ∈ C.CY, ssub B M ∧ inc M B' := by
          intro U1 U2 hU1F hU2F hBU1 hnotU2 h12 hW1 hW2
          have hss1 : ssub B U1 := ⟨hBU1, fun e => hW1.2 (e ▸ sub_insert_self B i)⟩
          have hU1X := h_inc_X U1 hU1F hss1 (inc_symm hW1)
          have hU1CY := h_in_CY U1 hU1F hss1 hU1X
          have hBU2 : inc B U2 := ⟨hnotU2, fun h => hW2.2 (sub_trans h (sub_insert_self B i))⟩
          have hU2X : ssub U2 X := by
            cases inc_or_comp U2 X with
            | inl hc =>
              cases hc with
              | inl h => exact ⟨h, fun e => hW2.1 (e ▸ sub_insert_of_sub hBX.1 hXi)⟩
              | inr h => exact False.elim (hW2.1 (sub_trans (sub_insert_of_sub hBX.1 hXi) h))
            | inr hi =>
              exact False.elim (hfree B hBF X hXF U1 hU1F U2 hU2F
                ⟨⟨hBX, hss1, inc_symm hU1X⟩, inc_symm hBU2, hi, inc_symm h12⟩)
          have hU2T : U2 ∈ T := List.mem_filter.mpr ⟨hU2F, decide_eq_true ⟨ne_empty_of_inc (inc_symm h12), sub_trans hU2X.1 hXa⟩⟩
          obtain ⟨B', hB'T, hU2B', hB'X, hcovB'⟩ := exists_covered_by hU2T hU2X
          have hB'ne : B' ≠ B := fun e => hBU2.2 (e ▸ hU2B')
          have h1B' : inc U1 B' := ⟨fun h => hU1X.1 (sub_trans h hB'X.1), fun h => h12.2 (sub_trans hU2B' h)⟩
          exact ⟨B', hB'T, hB'ne, hB'X, hcovB', U1, hU1CY, hss1, h1B'⟩
        cases hcomp_R_or_S with
        | inl hBS => exact hbranch S Q hSF hQF hBS (fun h => hnot_both hBS h) hv.1.2.2 hv.2.2.1 hv.2.2.2
        | inr hBQ => exact hbranch Q S hQF hSF hBQ (fun h => hnot_both h hBQ) (inc_symm hv.1.2.2) hv.2.2.2 hv.2.2.1
    -- Iterate hstep_jump on (B, B', M) to produce an infinite strictly increasing chain in C.CY!
    obtain ⟨B0, hB0T, _, hB0X, hcovB0⟩ := exists_covered_by hET hEX
    suffices hinf : ∀ k : Nat, ∀ B ∈ T, ∀ B' ∈ T, ∀ M ∈ C.CY,
        ssub B X → (∀ D ∈ T, sub B D → sub D X → D = B ∨ D = X) →
        ssub B' X → (∀ D ∈ T, sub B' D → sub D X → D = B' ∨ D = X) →
        ssub B M → inc M B' → n - sCard M ≤ k → False by
      obtain ⟨B1, hB1T, _, hB1X, hcovB1, M1, hM1CY, hB0M1, hM1B1⟩ := hstep_jump B0 hB0T hB0X hcovB0
      exact hinf (n - sCard M1) B0 hB0T B1 hB1T M1 hM1CY hB0X hcovB0 hB1X hcovB1 hB0M1 hM1B1 (Nat.le_refl _)
    intro k; induction k with
    | zero =>
      intro _ _ B' hB'T M hMCY _ _ hB'X hcovB' _ hMB' hle
      obtain ⟨B2, hB2T, _, hB2X, hcovB2, M2, hM2CY, hB'M2, hM2B2⟩ := hstep_jump B' hB'T hB'X hcovB'
      have hMlt : ssub M M2 := by
        cases C.hCY_chain M hMCY M2 hM2CY with
        | inl h => exact ⟨h, fun e => hMB'.2 (e ▸ hB'M2.1)⟩
        | inr h => exact False.elim (hMB'.2 (sub_trans hB'M2.1 h))
      have h1 := sCard_lt_of_ssub hMlt
      have h2 := sCard_le_n M2
      omega
    | succ k ih =>
      intro _ _ B' hB'T M hMCY _ _ hB'X hcovB' _ hMB' hle
      obtain ⟨B2, hB2T, _, hB2X, hcovB2, M2, hM2CY, hB'M2, hM2B2⟩ := hstep_jump B' hB'T hB'X hcovB'
      have hMlt : ssub M M2 := by
        cases C.hCY_chain M hMCY M2 hM2CY with
        | inl h => exact ⟨h, fun e => hMB'.2 (e ▸ hB'M2.1)⟩
        | inr h => exact False.elim (hMB'.2 (sub_trans hB'M2.1 h))
      have h1 := sCard_lt_of_ssub hMlt
      exact ih B' hB'T B2 hB2T M2 hM2CY hB'X hcovB' hB2X hcovB2 hB'M2 hM2B2 (by omega)

-- ============================================================================
-- Section 8: Inseparable bound, Separable induction, and Exact sat*(n, Vhat)
-- ============================================================================

-- Helper: lowerTree F a length is >= 1 (since a ∈ lowerTree F a and a ≠ empty).
theorem mem_lowerTree_self {n : Nat} {F : List (SetN n)} {a : SetN n}
    (haF : a ∈ F) (hane : a ≠ sEmpty n) : a ∈ lowerTree F a :=
  List.mem_filter.mpr ⟨haF, decide_eq_true ⟨hane, sub_refl a⟩⟩

-- Unified bound for InsepCfg (handles Case I and Case II with N ≠ [n] simultaneously!).
theorem inseparable_cfg_ge_n_add_2 {n : Nat} {F : List (SetN n)}
    (hsat : VHatSat F) (hinsep : IsInseparable F) (C : InsepCfg F) :
    n + 2 ≤ F.length := by
  have ⟨hempty, _⟩ := lemma_empty_full_mem hsat
  let T := lowerTree F C.Abar
  have hTnd : T.Nodup := nodup_filter_ok _ hsat.1
  have hAbar_ne : C.Abar ≠ sEmpty n := ne_empty_of_inc (inc_symm C.hY_inc_Abar)
  have hAbar_T : C.Abar ∈ T := mem_lowerTree_self (C.hAm.2.1 C.Abar C.hAbar) hAbar_ne
  have hT_nonempty : ∀ X ∈ T, X ≠ sEmpty n := fun X hX => (of_decide_eq_true (List.mem_filter.mp hX).2).1
  have hT_sub : ∀ X ∈ T, sub X C.Abar := fun X hX => (of_decide_eq_true (List.mem_filter.mp hX).2).2
  have htree := lemma_forest_tree hsat hinsep C.hAm C.hAl C.hAbar
  have hcov := lemma_count2 hsat hinsep C
  let A' := C.A.erase C.Abar
  let OutSlots : List (List (SetN n)) := C.CY :: A'.map (fun a => lowerTree F a)
  have hOut_len : OutSlots.length = 1 + A'.length := by
    simp [OutSlots, List.length_map]; omega
  have hA'_len : 2 ≤ A'.length := by
    have h1 := length_erase_pos C.hAbar
    change A'.length + 1 = C.A.length at h1
    have h2 := C.hAl; omega
  have hOut_one : ∀ U ∈ T, (∀ X ∈ T, ¬ ssub X U) →
      ∀ S ∈ OutSlots, ∀ W1 ∈ S, ∀ W2 ∈ S, ∀ x1 x2 : Fin n,
        diffSingle U W1 x1 → diffSingle U W2 x2 → x1 = x2 := by
    intro U hUT _ S hS W1 hW1 W2 hW2 x1 x2 hd1 hd2
    by_cases heq : x1 = x2
    · exact heq
    · exfalso
      have hinc := diffSingle_inc_of_ne hd1 hd2 heq
      cases List.mem_cons.mp hS with
      | inl eS =>
        subst eS
        cases C.hCY_chain W1 hW1 W2 hW2 with
        | inl h => exact hinc.1 h
        | inr h => exact hinc.2 h
      | inr hm =>
        obtain ⟨a, ha_er, rfl⟩ := List.mem_map.mp hm
        have haA := List.mem_of_mem_erase ha_er
        have hane := ne_of_mem_erase_nd C.hAm.1 ha_er
        have hW1a := (of_decide_eq_true (List.mem_filter.mp hW1).2).2
        have hW2a := (of_decide_eq_true (List.mem_filter.mp hW2).2).2
        have hUa : sub U a := by
          intro k hk
          by_cases hkx : k = x1
          · exact hW2a k (hd2.2.2 k hk (hkx ▸ heq))
          · exact hW1a k (hd1.2.2 k hk hkx)
        have ⟨hUF, hUd⟩ := List.mem_filter.mp hUT
        have ⟨hUne, hUAbar⟩ := of_decide_eq_true hUd
        exact lemma_size3 hsat hinsep C.hAm C.hAl hUF hUne C.hAbar haA (Ne.symm hane) hUAbar hUa
  -- Minimal witness property: every minimal U ∈ T (if sCard U ≥ 2) has W ∈ T or W in some slot of OutSlots!
  -- (If sCard U = 1, tree_exact_count uses h_one_case: 1 ≤ OutSlots.length! We handle sCard U = 1 cleanly by noting
  --  if sCard U = 1 then hmin_wit is only invoked on Mlist/Usub when sCard M ≥ 2, and sCard U* ≥ sCard M ≥ 2!)
  have hmin_wit : ∀ U ∈ T, (∀ X ∈ T, ¬ ssub X U) →
      ∀ x : Fin n, U x = true →
        (∃ W ∈ T, diffSingle U W x) ∨
        (∃ S ∈ OutSlots, ∃ W ∈ S, diffSingle U W x) := by
    intro U hUT hUmin x hUx
    have ⟨hUF, hUd⟩ := List.mem_filter.mp hUT
    have ⟨hUne, hUAbar⟩ := of_decide_eq_true hUd
    by_cases hU1 : sCard U = 1
    · -- For sCard U = 1, U = {x}; since |A'| >= 2, pick a1 in A' missing x (else U sub Abar, a1 contradicts lemma_size3).
      have hU_eq : ∀ k : Fin n, U k = true → k = x := by
        intro k hk
        by_cases hkx : k = x
        · exact hkx
        · exfalso
          have hlt := countP_lt (p := fun m => sErase U x m) (q := fun m => U m)
            (fun m _ hm => sub_erase_self U x m hm) (List.mem_finRange x) (by simp [sErase]) hUx
          have hpos : 0 < sCard (sErase U x) := sCard_pos_of_true (i := k) (by simp [sErase, hkx, hk])
          change sCard (sErase U x) < sCard U at hlt
          omega
      cases hA' : A' with
      | nil => rw [hA'] at hA'_len; simp at hA'_len
      | cons a1 rest =>
        cases rest with
        | nil => rw [hA'] at hA'_len; simp at hA'_len
        | cons a2 _ =>
          have ha1_er : a1 ∈ A' := hA' ▸ List.mem_cons_self ..
          have ha2_er : a2 ∈ A' := hA' ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..)
          have ha1A := List.mem_of_mem_erase ha1_er
          have ha2A := List.mem_of_mem_erase ha2_er
          have hne1 : a1 ≠ C.Abar := ne_of_mem_erase_nd C.hAm.1 ha1_er
          have hne2 : a2 ≠ C.Abar := ne_of_mem_erase_nd C.hAm.1 ha2_er
          have ha1_f : a1 x = false := by
            cases hv : a1 x
            · rfl
            · exfalso
              have hUa1 : sub U a1 := fun k hk => (hU_eq k hk) ▸ hv
              exact lemma_size3 hsat hinsep C.hAm C.hAl hUF hUne C.hAbar ha1A (Ne.symm hne1) hUAbar hUa1
          have ha1_ne : a1 ≠ sEmpty n := ne_empty_of_inc (C.hAm.2.2.1 a1 ha1A C.Abar C.hAbar hne1)
          have hslot : lowerTree F a1 ∈ OutSlots :=
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a1, ha1_er, rfl⟩)
          exact Or.inr ⟨lowerTree F a1, hslot, a1, mem_lowerTree_self (C.hAm.2.1 a1 ha1A) ha1_ne,
            hUx, ha1_f, fun k hk hne => False.elim (hne (hU_eq k hk))⟩
    · have hU_pos : 0 < sCard U := by
        by_cases hz : sCard U = 0
        · exact False.elim (hUne (sCard_eq_zero_iff.mp hz))
        · omega
      have hU_ge2 : 2 ≤ sCard U := by omega
      have hUmin_F : ∀ X ∈ F, X ≠ sEmpty n → ¬ ssub X U := fun X hXF hXne hXU =>
        hUmin X (List.mem_filter.mpr ⟨hXF, decide_eq_true ⟨hXne, sub_trans hXU.1 hUAbar⟩⟩) hXU
      obtain ⟨W, hWF, hWne, hWd⟩ := lemma_minimal_ge2 hsat hUF hU_ge2 hUmin_F hUx
      by_cases hWT : W ∈ T
      · exact Or.inl ⟨W, hWT, hWd⟩
      · right
        by_cases hWU : W ∈ upperOf F C.A
        · cases C.hU_cov W hWU with
          | inl hWCX =>
            exfalso
            have hx_W := C.hCX_ge_Abar W hWCX x (hUAbar x hUx)
            rw [hWd.2.1] at hx_W; cases hx_W
          | inr hWCY =>
            exact ⟨C.CY, List.mem_cons_self .., W, hWCY, hWd⟩
        · obtain ⟨a, haA, hcomp⟩ := C.hAm.2.2.2 W hWF
          have ha_ne : a ≠ C.Abar := by
            intro e; subst e
            cases hcomp with
            | inl h => exact hWT (List.mem_filter.mpr ⟨hWF, decide_eq_true ⟨hWne, h⟩⟩)
            | inr h =>
              have hx_W := h x (hUAbar x hUx)
              rw [hWd.2.1] at hx_W; cases hx_W
          cases hcomp with
          | inl hWa =>
            have hslot : lowerTree F a ∈ OutSlots :=
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, List.mem_erase_of_ne ha_ne |>.mpr haA, rfl⟩)
            exact ⟨lowerTree F a, hslot, W, List.mem_filter.mpr ⟨hWF, decide_eq_true ⟨hWne, hWa⟩⟩, hWd⟩
          | inr haW =>
            cases eq_or_ssub_of_sub haW with
            | inl e =>
              have hslot : lowerTree F a ∈ OutSlots :=
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, List.mem_erase_of_ne ha_ne |>.mpr haA, rfl⟩)
              exact ⟨lowerTree F a, hslot, W, List.mem_filter.mpr ⟨hWF, decide_eq_true ⟨hWne, e ▸ sub_refl a⟩⟩, hWd⟩
            | inr hs => exact False.elim (hWU (List.mem_filter.mpr ⟨hWF, decide_eq_true ⟨a, haA, hs⟩⟩))
  have htree_cnt := tree_exact_count T hTnd C.Abar hAbar_T hT_nonempty hT_sub htree hcov
    OutSlots hOut_one hmin_wit (fun _ _ _ _ => Or.inl (by omega))
  rw [hOut_len] at htree_cnt
  have hcnt1 := lemma_count1_strong hsat C
  -- Partition F \ {empty} into T and F_rest = F.filter (X ≠ empty ∧ X ∉ T)!
  let Frest := F.filter (fun X => decide (X ≠ sEmpty n ∧ X ∉ T))
  have hpart : 1 + T.length + Frest.length = F.length := by
    have hsum : ∀ xs : List (SetN n),
        xs.countP (fun X => decide (X = sEmpty n)) +
        xs.countP (fun X => decide (X ∈ T)) +
        xs.countP (fun X => decide (X ≠ sEmpty n ∧ X ∉ T)) = xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases he : a = sEmpty n
        · have hnotT : a ∉ T := fun h => hT_nonempty a h he
          have h1' : decide (a = sEmpty n) = true := decide_eq_true he
          have h2' : decide (a ∈ T) = false := decide_eq_false hnotT
          have h3' : decide (a ≠ sEmpty n ∧ a ∉ T) = false := decide_eq_false (fun ⟨h, _⟩ => h he)
          rw [h1', h2', h3']; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
        · by_cases hT : a ∈ T
          · have h1' : decide (a = sEmpty n) = false := decide_eq_false he
            have h2' : decide (a ∈ T) = true := decide_eq_true hT
            have h3' : decide (a ≠ sEmpty n ∧ a ∉ T) = false := decide_eq_false (fun ⟨_, h⟩ => h hT)
            rw [h1', h2', h3']; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
          · have h1' : decide (a = sEmpty n) = false := decide_eq_false he
            have h2' : decide (a ∈ T) = false := decide_eq_false hT
            have h3' : decide (a ≠ sEmpty n ∧ a ∉ T) = true := decide_eq_true ⟨he, hT⟩
            rw [h1', h2', h3']; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
    have h1 := hsum F
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter] at h1
    have hE_len : (F.filter (fun X => decide (X = sEmpty n))).length = 1 := by
      apply Nat.le_antisymm
      · apply length_le_of_subset_nodup (nodup_filter_ok _ hsat.1) (l2 := [sEmpty n])
        intro X hX; exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hX).2)
      · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hempty, decide_eq_true rfl⟩)
    have hT_len : (F.filter (fun X => decide (X ∈ T))).length = T.length := by
      apply Nat.le_antisymm
      · apply length_le_of_subset_nodup (nodup_filter_ok _ hsat.1)
        intro X hX; exact of_decide_eq_true (List.mem_filter.mp hX).2
      · apply length_le_of_subset_nodup hTnd
        intro X hX; exact List.mem_filter.mpr ⟨(List.mem_filter.mp hX).1, decide_eq_true hX⟩
    rw [hE_len, hT_len] at h1
    exact h1
  have hle_n : sCard C.Abar ≤ n := sCard_le_n C.Abar
  change (n - sCard C.Abar) + (1 + A'.length) ≤ Frest.length at hcnt1
  omega

-- Helper: build InsepCfg from minimal elements S of U!
theorem inseparable_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 3 ≤ n)
    (hsat : VHatSat F) (hinsep : IsInseparable F) (hno_a3 : ¬ IsA3Free F) :
    n + 2 ≤ F.length := by
  have ⟨hempty, hfull⟩ := lemma_empty_full_mem hsat
  obtain ⟨A, hAm, hAl, hAmin⟩ := exists_min_upper_antichain hno_a3
  let U := upperOf F A
  have hUa3 : IsA3Free U := upper_a3Free hsat.1 hAm hAl hAmin
  have hfull_U : sFull n ∈ U := by
    refine List.mem_filter.mpr ⟨hfull, decide_eq_true ?_⟩
    cases hA : A with
    | nil => rw [hA] at hAl; simp at hAl
    | cons a rest =>
      cases rest with
      | nil => rw [hA] at hAl; simp at hAl
      | cons b _ =>
        have haA : a ∈ A := by rw [hA]; exact List.mem_cons_self ..
        have hbA : b ∈ A := by rw [hA]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
        have hab : a ≠ b := fun e => (List.nodup_cons.mp (hA ▸ hAm.1)).1 (e ▸ List.mem_cons_self ..)
        have hna_full : a ≠ sFull n := ne_full_of_inc (hAm.2.2.1 a haA b hbA hab)
        exact ⟨a, by rw [← hA]; exact haA, sub_full a, hna_full⟩
  -- Helper: extend any chain C1 ⊆ U to a maximal chain CX in F from Abar to sFull n,
  -- and set CY = C2.filter (∉ CX).
  -- First, clean helper to deduplicate a list.
  let dedup : List (SetN n) → List (SetN n) := List.eraseDups
  have hbuild_cfg : ∀ (Abar Y : SetN n) (C1 C2 : List (SetN n)),
      Abar ∈ A → Y ∈ U → inc Y Abar →
      (∀ a ∈ A, a ≠ Abar → ssub a Y) →
      IsChain C1 → IsChain C2 →
      (∀ x ∈ C1, x ∈ U) → (∀ x ∈ C2, x ∈ U) →
      (∀ x ∈ U, x ∈ C1 ∨ x ∈ C2) →
      (∀ x ∈ C1, sub Abar x) →
      Y ∈ C2 → (∀ x ∈ C2, sub Y x) →
      Nonempty (InsepCfg F) := by
    intro Abar Y C1 C2 hAbar hYU hYAbar hA'Y hC1c hC2c hC1U hC2U hUcov hC1ge hY2 hC2ge
    have hdedup_nodup : ∀ k : Nat, ∀ l : List (SetN n), l.length ≤ k → l.eraseDups.Nodup := by
      intro k; induction k with
      | zero =>
        intro l hle; cases l with
        | nil => exact List.nodup_nil
        | cons _ _ => simp at hle
      | succ k ih =>
        intro l hle; cases l with
        | nil => exact List.nodup_nil
        | cons a as =>
          simp only [List.eraseDups_cons]
          have hlen : (as.filter (fun b => !b == a)).length ≤ k := by
            have := List.length_filter_le (fun b => !b == a) as
            simp only [List.length_cons] at hle; omega
          refine List.nodup_cons.mpr ⟨?_, ih _ hlen⟩
          intro hm
          have hmem := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
          simp at hmem
    let ch0 := (Abar :: sFull n :: C1).eraseDups
    have hch0_nd : ch0.Nodup := hdedup_nodup _ _ (Nat.le_refl _)
    have hch0_sub : ∀ x ∈ ch0, x = Abar ∨ x ∈ U := fun x hx => by
      rcases List.mem_cons.mp ((List.mem_eraseDups).mp hx) with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr hfull_U
        · exact Or.inr (hC1U x h2)
    have hch0_chain : IsChain ch0 := fun x hx y hy => by
      have hx' := (List.mem_eraseDups).mp hx
      have hy' := (List.mem_eraseDups).mp hy
      rcases List.mem_cons.mp hx' with rfl | hx1
      · rcases List.mem_cons.mp hy' with rfl | hy1
        · exact comp_refl _
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact Or.inl (sub_full _)
          · exact Or.inl (hC1ge y hy2)
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact Or.inr (sub_full _)
        · rcases List.mem_cons.mp hy' with rfl | hy1
          · exact Or.inr (hC1ge x hx2)
          · rcases List.mem_cons.mp hy1 with rfl | hy2
            · exact Or.inl (sub_full _)
            · exact hC1c x hx2 y hy2
    have hch0_ge : ∀ x ∈ ch0, sub Abar x := fun x hx => by
      rcases List.mem_cons.mp ((List.mem_eraseDups).mp hx) with rfl | h1
      · exact sub_refl _
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact sub_full _
        · exact hC1ge x h2
    have hAb0 : Abar ∈ ch0 := (List.mem_eraseDups).mpr (List.mem_cons_self ..)
    have hFu0 : sFull n ∈ ch0 := (List.mem_eraseDups).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    -- Extend ch0 to a maximal chain CX in F (no w ∈ F strictly between any covering pair in CX)!
    have hext : ∀ k : Nat, ∀ ch : List (SetN n),
        ch.Nodup → IsChain ch → (∀ x ∈ ch, x = Abar ∨ x ∈ U) →
        Abar ∈ ch → sFull n ∈ ch → (∀ x ∈ ch, sub Abar x) →
        F.length - ch.length ≤ k →
        ∃ CX : List (SetN n), CX.Nodup ∧ IsChain CX ∧ (∀ x ∈ CX, x = Abar ∨ x ∈ U) ∧
          Abar ∈ CX ∧ sFull n ∈ CX ∧ (∀ x ∈ CX, sub Abar x) ∧
          (∀ x ∈ ch, x ∈ CX) ∧
          (∀ x ∈ CX, ∀ z ∈ CX, ssub x z →
            (∀ y ∈ CX, sub x y → sub y z → y = x ∨ y = z) →
            ∀ w ∈ F, sub x w → sub w z → w = x ∨ w = z) := by
      intro k; induction k with
      | zero =>
        intro ch hnd hc hsub hAb hFu hge hle
        refine ⟨ch, hnd, hc, hsub, hAb, hFu, hge, fun _ h => h, fun x _ z _ _ hcov w hw hxw hwz => ?_⟩
        by_cases hm : w ∈ ch
        · exact hcov w hm hxw hwz
        · exfalso
          have hsubF : ∀ y ∈ w :: ch, y ∈ F := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hw
            · cases hsub y hy' with | inl e => exact e ▸ hAm.2.1 Abar hAbar | inr hu => exact (List.mem_filter.mp hu).1
          have hlen := length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hm, hnd⟩) hsubF
          simp only [List.length_cons] at hlen; omega
      | succ k ih =>
        intro ch hnd hc hsub hAb hFu hge hle
        by_cases hdone : ∀ x ∈ ch, ∀ z ∈ ch, ssub x z →
            (∀ y ∈ ch, sub x y → sub y z → y = x ∨ y = z) →
            ∀ w ∈ F, sub x w → sub w z → w = x ∨ w = z
        · exact ⟨ch, hnd, hc, hsub, hAb, hFu, hge, fun _ h => h, hdone⟩
        · have hex : ∃ x ∈ ch, ∃ z ∈ ch, ssub x z ∧
              (∀ y ∈ ch, sub x y → sub y z → y = x ∨ y = z) ∧
              ∃ w ∈ F, w ∉ ch ∧ sub x w ∧ sub w z := by
            by_cases hh : ∃ x ∈ ch, ∃ z ∈ ch, ssub x z ∧
                (∀ y ∈ ch, sub x y → sub y z → y = x ∨ y = z) ∧
                ∃ w ∈ F, w ∉ ch ∧ sub x w ∧ sub w z
            · exact hh
            · exfalso; apply hdone; intro x hx z hz hxz hcov w hw hxw hwz
              by_cases hm : w ∈ ch
              · exact hcov w hm hxw hwz
              · exact False.elim (hh ⟨x, hx, z, hz, hxz, hcov, w, hw, hm, hxw, hwz⟩)
          obtain ⟨x, hx, z, hz, hxz, hcov, w, hwF, hwnch, hxw, hwz⟩ := hex
          have hch' : IsChain (w :: ch) := by
            intro p hp q hq
            have hwy : ∀ y ∈ ch, comp w y := fun y hy => by
              cases hc x hx y hy with
              | inr hyx => exact Or.inr (sub_trans hyx hxw)
              | inl hxy =>
                cases hc z hz y hy with
                | inl hzy => exact Or.inl (sub_trans hwz hzy)
                | inr hyz =>
                  cases hcov y hy hxy hyz with
                  | inl e => exact Or.inr (e ▸ hxw)
                  | inr e => exact Or.inl (e ▸ hwz)
            rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
            · exact comp_refl _
            · exact hwy q hq'
            · exact comp_symm (hwy p hp')
            · exact hc p hp' q hq'
          have hsub' : ∀ y ∈ w :: ch, y = Abar ∨ y ∈ U := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · right; exact List.mem_filter.mpr ⟨hwF, decide_eq_true ⟨Abar, hAbar,
                ssub_of_sub_of_ssub (hge x hx) ⟨hxw, fun e => hwnch (e ▸ hx)⟩⟩⟩
            · exact hsub y hy'
          have hge' : ∀ y ∈ w :: ch, sub Abar y := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact sub_trans (hge x hx) hxw
            · exact hge y hy'
          have hsubF' : ∀ y ∈ w :: ch, y ∈ F := fun y hy => by
            cases hsub' y hy with | inl e => exact e ▸ hAm.2.1 Abar hAbar | inr hu => exact (List.mem_filter.mp hu).1
          have hlen' : (w :: ch).length ≤ F.length := length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hwnch, hnd⟩) hsubF'
          simp only [List.length_cons] at hlen'
          obtain ⟨CX, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (w :: ch) (List.nodup_cons.mpr ⟨hwnch, hnd⟩)
            hch' hsub' (List.mem_cons_of_mem w hAb) (List.mem_cons_of_mem w hFu) hge' (by simp only [List.length_cons]; omega)
          exact ⟨CX, h1, h2, h3, h4, h5, h6, fun y hy => h7 y (List.mem_cons_of_mem w hy), h8⟩
    obtain ⟨CX, hCX_nd, hCX_chain, hCX_sub, hAbCX, hFuCX, hCX_ge, hch0_CX, hCX_cov⟩ :=
      hext (F.length - ch0.length) ch0 hch0_nd hch0_chain hch0_sub hAb0 hFu0 hch0_ge (Nat.le_refl _)
    let CY := (C2.eraseDups).filter (fun x => decide (x ∉ CX))
    have hCY_nd : CY.Nodup := nodup_filter_ok _ (hdedup_nodup _ _ (Nat.le_refl _))
    have hCY_sub : ∀ x ∈ CY, x ∈ U := fun x hx =>
      hC2U x ((List.mem_eraseDups).mp (List.mem_filter.mp hx).1)
    have hCY_chain : IsChain CY := fun x hx y hy =>
      hC2c x ((List.mem_eraseDups).mp (List.mem_filter.mp hx).1) y ((List.mem_eraseDups).mp (List.mem_filter.mp hy).1)
    have hY_not_CX : Y ∉ CX := fun hm => hYAbar.2 (hCX_ge Y hm)
    have hY_CY : Y ∈ CY :=
      List.mem_filter.mpr ⟨(List.mem_eraseDups).mpr hY2, decide_eq_true hY_not_CX⟩
    have hCY_ge_Y : ∀ x ∈ CY, sub Y x := fun x hx =>
      hC2ge x ((List.mem_eraseDups).mp (List.mem_filter.mp hx).1)
    have hCX_CY_disj : ∀ x ∈ CX, x ∉ CY := fun x hx hm =>
      (of_decide_eq_true (List.mem_filter.mp hm).2) hx
    have hU_cov : ∀ x ∈ U, x ∈ CX ∨ x ∈ CY := fun x hx => by
      by_cases hm : x ∈ CX
      · exact Or.inl hm
      · cases hUcov x hx with
        | inl h1 => exact Or.inl (hch0_CX x ((List.mem_eraseDups).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))))
        | inr h2 => exact Or.inr (List.mem_filter.mpr ⟨(List.mem_eraseDups).mpr h2, decide_eq_true hm⟩)
    exact ⟨{
      A := A, Abar := Abar, Y := Y, CX := CX, CY := CY,
      hAm := hAm, hAl := hAl, hAmin := hAmin, hAbar := hAbar,
      hY_U := hYU, hY_inc_Abar := hYAbar, hA'_sub_Y := hA'Y,
      hCX_nd := hCX_nd, hCX_sub := hCX_sub, hCX_chain := hCX_chain,
      hAbar_CX := hAbCX, hFull_CX := hFuCX,
      hCX_max := hCX_cov,
      hCY_nd := hCY_nd, hCY_sub := hCY_sub, hCY_chain := hCY_chain,
      hY_CY := hY_CY, hCY_ge_Y := hCY_ge_Y, hCX_CY_disj := hCX_CY_disj,
      hU_cov := hU_cov, hCX_ge_Abar := hCX_ge
    }⟩
  -- Extract minimal elements of U!
  have hminU_ex : ∀ x ∈ U, ∃ m ∈ U, sub m x ∧ ∀ y ∈ U, ¬ ssub y m := fun x hx => exists_minimal_below hx
  let mins := U.filter (fun m => decide (∀ y ∈ U, ¬ ssub y m))
  have hmins_nd : mins.Nodup := nodup_filter_ok _ (nodup_filter_ok _ hsat.1)
  have hmins_anti : IsAntichain mins := by
    intro x hx y hy hne
    cases inc_or_comp x y with
    | inr hi => exact hi
    | inl hc =>
      exfalso
      cases hc with
      | inl hxy => exact of_decide_eq_true (List.mem_filter.mp hy).2 x (List.mem_filter.mp hx).1 ⟨hxy, hne⟩
      | inr hyx => exact of_decide_eq_true (List.mem_filter.mp hx).2 y (List.mem_filter.mp hy).1 ⟨hyx, hne.symm⟩
  have hmins_le2 : mins.length ≤ 2 := by
    by_cases hle : mins.length ≤ 2
    · exact hle
    · exfalso
      cases hms' : mins with
      | nil => simp [hms'] at hle
      | cons m1 r1 =>
        cases r1 with
        | nil => simp [hms'] at hle
        | cons m2 r2 =>
          cases r2 with
          | nil => simp [hms'] at hle
          | cons m3 _ =>
            have h1 := (List.mem_filter.mp (hms' ▸ List.mem_cons_self ..)).1
            have h2 := (List.mem_filter.mp (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_self ..))).1
            have h3 := (List.mem_filter.mp (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_of_mem m2 (List.mem_cons_self ..)))).1
            have hnd' : (m1 :: m2 :: m3 :: _).Nodup := hms' ▸ hmins_nd
            have hn12 : m1 ≠ m2 := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_cons_self ..)
            have hn13 : m1 ≠ m3 := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_cons_of_mem m2 (List.mem_cons_self ..))
            have hn23 : m2 ≠ m3 := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (e ▸ List.mem_cons_self ..)
            exact hUa3 m1 h1 m2 h2 m3 h3
              ⟨hmins_anti m1 (hms' ▸ List.mem_cons_self ..) m2 (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_self ..)) hn12,
               hmins_anti m2 (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_self ..)) m3 (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_of_mem m2 (List.mem_cons_self ..))) hn23,
               hmins_anti m1 (hms' ▸ List.mem_cons_self ..) m3 (hms' ▸ List.mem_cons_of_mem m1 (List.mem_cons_of_mem m2 (List.mem_cons_self ..))) hn13⟩
  have hmins_ne : mins ≠ [] := by
    obtain ⟨m, hmU, _, hmmin⟩ := hminU_ex (sFull n) hfull_U
    have hm : m ∈ mins := List.mem_filter.mpr ⟨hmU, decide_eq_true hmmin⟩
    intro e; rw [e] at hm; cases hm
  -- Case split on mins.length ∈ {1, 2}!
  cases hms : mins with
  | nil => exact False.elim (hmins_ne hms)
  | cons N rest =>
    cases rest with
    | nil =>
      -- CASE II: |S| = 1, S = {N}!
      have hN_U : N ∈ U := (List.mem_filter.mp (hms ▸ List.mem_cons_self ..)).1
      have hN_F : N ∈ F := (List.mem_filter.mp hN_U).1
      have hU_ge_N : ∀ x ∈ U, sub N x := by
        intro x hx
        obtain ⟨m, hmU, hmx, hmmin⟩ := hminU_ex x hx
        have hm_mins : m ∈ mins := List.mem_filter.mpr ⟨hmU, decide_eq_true hmmin⟩
        rw [hms] at hm_mins
        have hmeq : m = N := List.mem_singleton.mp hm_mins
        exact hmeq ▸ hmx
      by_cases hN_full : N = sFull n
      · -- N = [n] => F.erase (sEmpty n) is V-saturated! Apply sat_V_ge_n_add_1!
        let F' := F.erase (sEmpty n)
        have hF'_len : F'.length + 1 = F.length := length_erase_pos hempty
        have hF'_nd : F'.Nodup := nodup_erase_ok _ hsat.1
        have hF'_free : VFree F' := by
          intro a ha b hb c hc hv
          have haF := List.mem_of_mem_erase ha
          have hbF := List.mem_of_mem_erase hb
          have hcF := List.mem_of_mem_erase hc
          have ha_ne : a ≠ sEmpty n := ne_of_mem_erase_nd hsat.1 ha
          -- Clean proof: a ⊆ a0 for some a0 ∈ A, and b, c ⊆ a0 or = [n] => contradicts lemma_forest_tree!
          have ha_le : ∃ a0 ∈ A, sub a a0 := by
            obtain ⟨a0, ha0, hc'⟩ := hAm.2.2.2 a haF
            cases hc' with
            | inl h => exact ⟨a0, ha0, h⟩
            | inr h =>
              cases eq_or_ssub_of_sub h with
              | inl e => exact ⟨a0, ha0, e ▸ sub_refl _⟩
              | inr hs =>
                have hU' : a ∈ U := List.mem_filter.mpr ⟨haF, decide_eq_true ⟨a0, ha0, hs⟩⟩
                have haf : a = sFull n := sub_antisymm (sub_full a) (hN_full ▸ hU_ge_N a hU')
                exact False.elim (hv.1.2 (sub_antisymm hv.1.1 (haf ▸ sub_full b)))
          obtain ⟨a0, ha0, ha_a0⟩ := ha_le
          have hb_le : sub b a0 := by
            by_cases hbU : b ∈ U
            · exfalso; have hbf : b = sFull n := sub_antisymm (sub_full b) (hN_full ▸ hU_ge_N b hbU)
              exact hv.2.2.2 (hbf ▸ sub_full c)
            · obtain ⟨a1, ha1, hc'⟩ := hAm.2.2.2 b hbF
              cases hc' with
              | inl h =>
                have heq : a1 = a0 := by
                  by_cases he : a1 = a0; exact he
                  exact False.elim (lemma_size3 hsat hinsep hAm hAl haF ha_ne ha0 ha1 (Ne.symm he) ha_a0 (sub_trans hv.1.1 h))
                exact heq ▸ h
              | inr h =>
                cases eq_or_ssub_of_sub h with
                | inl e =>
                  have heq : a1 = a0 := by
                    by_cases he : a1 = a0; exact he
                    exact False.elim (lemma_size3 hsat hinsep hAm hAl haF ha_ne ha0 ha1 (Ne.symm he) ha_a0 (e ▸ hv.1.1))
                  exact heq ▸ (e ▸ sub_refl a1)
                | inr hs => exact False.elim (hbU (List.mem_filter.mpr ⟨hbF, decide_eq_true ⟨a1, ha1, hs⟩⟩))
          have hc_le : sub c a0 := by
            by_cases hcU : c ∈ U
            · exfalso; have hcf : c = sFull n := sub_antisymm (sub_full c) (hN_full ▸ hU_ge_N c hcU)
              exact hv.2.2.1 (hcf ▸ sub_full b)
            · obtain ⟨a2, ha2, hc'⟩ := hAm.2.2.2 c hcF
              cases hc' with
              | inl h =>
                have heq : a2 = a0 := by
                  by_cases he : a2 = a0; exact he
                  exact False.elim (lemma_size3 hsat hinsep hAm hAl haF ha_ne ha0 ha2 (Ne.symm he) ha_a0 (sub_trans hv.2.1.1 h))
                exact heq ▸ h
              | inr h =>
                cases eq_or_ssub_of_sub h with
                | inl e =>
                  have heq : a2 = a0 := by
                    by_cases he : a2 = a0; exact he
                    exact False.elim (lemma_size3 hsat hinsep hAm hAl haF ha_ne ha0 ha2 (Ne.symm he) ha_a0 (e ▸ hv.2.1.1))
                  exact heq ▸ (e ▸ sub_refl a2)
                | inr hs => exact False.elim (hcU (List.mem_filter.mpr (show c ∈ F ∧ decide (∃ a ∈ A, ssub a c) = true from ⟨hcF, decide_eq_true ⟨a2, ha2, hs⟩⟩)))
          have htree := lemma_forest_tree hsat hinsep hAm hAl ha0
          have hmA : a ∈ lowerTree F a0 := List.mem_filter.mpr ⟨haF, decide_eq_true ⟨ha_ne, ha_a0⟩⟩
          have hmB : b ∈ lowerTree F a0 := List.mem_filter.mpr ⟨hbF, decide_eq_true ⟨ne_of_mem_erase_nd hsat.1 hb, hb_le⟩⟩
          have hmC : c ∈ lowerTree F a0 := List.mem_filter.mpr ⟨hcF, decide_eq_true ⟨ne_of_mem_erase_nd hsat.1 hc, hc_le⟩⟩
          cases htree a hmA b hmB c hmC hv.1.1 hv.2.1.1 with
          | inl h => exact hv.2.2.1 h
          | inr h => exact hv.2.2.2 h
        have hF'_sat : ∀ X : SetN n, X ∉ F' → ¬ VFree (X :: F') := by
          intro X hX hfr
          by_cases hXe : X = sEmpty n
          · subst hXe
            cases hA : A with
            | nil => rw [hA] at hAl; simp at hAl
            | cons a1 rest =>
              cases rest with
              | nil => rw [hA] at hAl; simp at hAl
              | cons a2 _ =>
                have h1A : a1 ∈ A := hA ▸ List.mem_cons_self ..
                have h2A : a2 ∈ A := hA ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..)
                have hne : a1 ≠ a2 := fun e => (List.nodup_cons.mp (hA ▸ hAm.1)).1 (e ▸ List.mem_cons_self ..)
                have hinc := hAm.2.2.1 a1 h1A a2 h2A hne
                have hm1 : a1 ∈ F' := List.mem_erase_of_ne (ne_empty_of_inc hinc) |>.mpr (hAm.2.1 a1 h1A)
                have hm2 : a2 ∈ F' := List.mem_erase_of_ne (ne_empty_of_inc (inc_symm hinc)) |>.mpr (hAm.2.1 a2 h2A)
                exact hfr (sEmpty n) (List.mem_cons_self ..) a1 (List.mem_cons_of_mem _ hm1) a2 (List.mem_cons_of_mem _ hm2)
                  ⟨⟨sub_empty a1, (ne_empty_of_inc hinc).symm⟩, ⟨sub_empty a2, (ne_empty_of_inc (inc_symm hinc)).symm⟩, hinc⟩
          · have hX_not_F : X ∉ F := fun hm => hX (List.mem_erase_of_ne hXe |>.mpr hm)
            have hmem_F' : ∀ y ∈ F, y ≠ sEmpty n → y ∈ X :: F' := fun y hyF hyne =>
              List.mem_cons_of_mem _ (List.mem_erase_of_ne hyne |>.mpr hyF)
            rcases vhat_of_add hsat.2.1 hsat.2.2 hX_not_F with ⟨b, hb, c, hc, _, _, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
            · exact hfr X (List.mem_cons_self ..) b (hmem_F' b hb (ne_empty_of_inc hv.1.2.2))
                c (hmem_F' c hc (ne_empty_of_inc (inc_symm hv.1.2.2))) hv.1
            · exact hfr a (hmem_F' a ha (ne_empty_of_inc (inc_symm hv.2.1)))
                X (List.mem_cons_self ..) c (hmem_F' c hc (ne_empty_of_inc (inc_symm hv.1.2.2))) hv.1
            · exact hF'_free a (List.mem_erase_of_ne (ne_empty_of_inc (inc_symm hv.2.1)) |>.mpr ha)
                b (List.mem_erase_of_ne (ne_empty_of_inc (inc_symm hv.2.2.1)) |>.mpr hb)
                c (List.mem_erase_of_ne (ne_empty_of_inc (inc_symm hv.2.2.2)) |>.mpr hc) hv.1
        have hV := sat_V_ge_n_add_1 (by omega) ⟨hF'_nd, hF'_free, hF'_sat⟩
        omega
      · -- N ≠ [n]: find Abar ∈ A incomparable to N, build InsepCfg!
        have hex_Ab : ∃ Abar ∈ A, inc N Abar := by
          by_cases hh : ∃ Abar ∈ A, inc N Abar
          · exact hh
          · exfalso
            have hall_above : ∀ a ∈ A, sub a N := fun a ha => by
              cases inc_or_comp N a with
              | inr hi => exact False.elim (hh ⟨a, ha, hi⟩)
              | inl hc =>
                cases hc with
                | inr h => exact h
                | inl hNa =>
                  obtain ⟨a', ha', hss⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
                  have hss' := ssub_of_ssub_of_sub hss hNa
                  exact False.elim ((hAm.2.2.1 a' ha' a ha (fun e => hss'.2 (e ▸ rfl))).1 hss'.1)
            apply hinsep N
            obtain ⟨a, ha, hss⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
            obtain ⟨k, _, hk⟩ := ssub_exists hss
            refine ⟨ne_empty_of_true (i := k) hk, hN_full, fun Z hZF => ?_⟩
            by_cases hZU : Z ∈ U
            · exact Or.inl (hU_ge_N Z hZU)
            · obtain ⟨a, ha, hc⟩ := hAm.2.2.2 Z hZF
              cases hc with
              | inl hZa => exact Or.inr (sub_trans hZa (hall_above a ha))
              | inr haZ =>
                cases eq_or_ssub_of_sub haZ with
                | inl e => exact Or.inr (e ▸ hall_above a ha)
                | inr hs => exact False.elim (hZU (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨a, ha, hs⟩⟩))
        obtain ⟨Abar, hAbar, hNAbar⟩ := hex_Ab
        have hA'N : ∀ a ∈ A, a ≠ Abar → ssub a N := fun a ha hne => by
          cases inc_or_comp a N with
          | inl hc =>
            cases hc with
            | inl haN =>
              refine ⟨haN, fun e => ?_⟩
              obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
              exact (hAm.2.2.1 a' ha' a ha (fun eq => hs.2 (eq ▸ e ▸ rfl))).1 (e ▸ hs.1)
            | inr hNa =>
              obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
              have hss' := ssub_of_ssub_of_sub hs hNa
              exact False.elim ((hAm.2.2.1 a' ha' a ha (fun e => hss'.2 (e ▸ rfl))).1 hss'.1)
          | inr hi =>
            exfalso
            have hnd3 : [a, Abar, N].Nodup := by
              refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton N⟩⟩
              · intro hm; rcases List.mem_cons.mp hm with rfl | h1
                · exact hne rfl
                · rcases List.mem_cons.mp h1 with rfl | h2; exact inc_ne hi rfl; cases h2
              · intro hm; rcases List.mem_cons.mp hm with rfl | h1; exact inc_ne (inc_symm hNAbar) rfl; cases h1
            have hsub3 : ∀ x ∈ [a, Abar, N], x ∈ A ∨ x ∈ U := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h1
              · exact Or.inl ha
              · rcases List.mem_cons.mp h1 with rfl | h2; exact Or.inl hAbar; rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hN_U; cases h3
            have hanti3 : IsAntichain [a, Abar, N] := by
              intro p hp q hq hneq
              rcases List.mem_cons.mp hp with rfl | hp1 <;> rcases List.mem_cons.mp hq with rfl | hq1
              · exact False.elim (hneq rfl)
              · rcases List.mem_cons.mp hq1 with rfl | hq2; exact hAm.2.2.1 p ha q hAbar hneq; rcases List.mem_cons.mp hq2 with rfl | h; exact hi; cases h
              · rcases List.mem_cons.mp hp1 with rfl | hp2; exact hAm.2.2.1 p hAbar q ha hneq; rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hi; cases h
              · rcases List.mem_cons.mp hp1 with rfl | hp2 <;> rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact False.elim (hneq rfl)
                · rcases List.mem_cons.mp hq2 with rfl | h; exact inc_symm hNAbar; cases h
                · rcases List.mem_cons.mp hp2 with rfl | h; exact hNAbar; cases h
                · rcases List.mem_cons.mp hp2 with rfl | h <;> rcases List.mem_cons.mp hq2 with rfl | h'
                  · exact False.elim (hneq rfl)
                  · cases h'
                  · cases h
                  · cases h
            have hNA := lemma_antichain hsat.1 hAm hAl hAmin hnd3 hsub3 hanti3 (by simp) N
              (List.mem_cons_of_mem a (List.mem_cons_of_mem Abar (List.mem_cons_self ..)))
            obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
            exact (hAm.2.2.1 a' ha' N hNA (fun e => hs.2 (e ▸ rfl))).1 hs.1
        -- Cover U ∪ {Abar} by 2 chains using two_chains_of_a3Free!
        have hUAbar_a3 : IsA3Free (Abar :: U) := by
          intro x hx y hy z hz ⟨hxy, hyz, hxz⟩
          have hnd3 : [x, y, z].Nodup := by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton z⟩⟩
            · intro hm; rcases List.mem_cons.mp hm with rfl | h1
              · exact inc_ne hxy rfl
              · rcases List.mem_cons.mp h1 with rfl | h2; exact inc_ne hxz rfl; cases h2
            · intro hm; rcases List.mem_cons.mp hm with rfl | h1; exact inc_ne hyz rfl; cases h1
          have hsub3 : ∀ w ∈ [x, y, z], w ∈ A ∨ w ∈ U := fun w hw => by
            have hw' : w ∈ Abar :: U := by
              rcases List.mem_cons.mp hw with rfl | h1; exact hx; rcases List.mem_cons.mp h1 with rfl | h2; exact hy; rcases List.mem_cons.mp h2 with rfl | h3; exact hz; cases h3
            cases List.mem_cons.mp hw' with | inl e => exact Or.inl (e ▸ hAbar) | inr hu => exact Or.inr hu
          have hanti3 : IsAntichain [x, y, z] := by
            intro p hp q hq hneq
            rcases List.mem_cons.mp hp with rfl | hp1 <;> rcases List.mem_cons.mp hq with rfl | hq1
            · exact False.elim (hneq rfl)
            · rcases List.mem_cons.mp hq1 with rfl | hq2; exact hxy; rcases List.mem_cons.mp hq2 with rfl | h; exact hxz; cases h
            · rcases List.mem_cons.mp hp1 with rfl | hp2; exact inc_symm hxy; rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hxz; cases h
            · rcases List.mem_cons.mp hp1 with rfl | hp2 <;> rcases List.mem_cons.mp hq1 with rfl | hq2
              · exact False.elim (hneq rfl)
              · rcases List.mem_cons.mp hq2 with rfl | h; exact hyz; cases h
              · rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hyz; cases h
              · rcases List.mem_cons.mp hp2 with rfl | h <;> rcases List.mem_cons.mp hq2 with rfl | h'
                · exact False.elim (hneq rfl)
                · cases h'
                · cases h
                · cases h
          have hallA := lemma_antichain hsat.1 hAm hAl hAmin hnd3 hsub3 hanti3 (by simp)
          have hnotU : ∀ w, w ∈ U → w ∈ A → False := fun w hwU hwA => by
            obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hwU).2
            exact (hAm.2.2.1 a' ha' w hwA (fun e => hs.2 (e ▸ rfl))).1 hs.1
          rcases List.mem_cons.mp hx with rfl | hxU
          · rcases List.mem_cons.mp hy with rfl | hyU
            · exact inc_ne hxy rfl
            · exact hnotU y hyU (hallA y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          · exact hnotU x hxU (hallA x (List.mem_cons_self ..))
        obtain ⟨D1, D2, hD1c, hD2c, hD1s, hD2s, hDcov⟩ := two_chains_of_a3Free (Abar :: U) hUAbar_a3
        let D1' := D1.filter (fun x => decide (x ≠ Abar))
        let D2' := D2.filter (fun x => decide (x ≠ Abar))
        have hD1U : ∀ x ∈ D1', x ∈ U := fun x hx =>
          (List.mem_cons.mp (hD1s x (List.mem_filter.mp hx).1)).resolve_left (of_decide_eq_true (List.mem_filter.mp hx).2)
        have hD2U : ∀ x ∈ D2', x ∈ U := fun x hx =>
          (List.mem_cons.mp (hD2s x (List.mem_filter.mp hx).1)).resolve_left (of_decide_eq_true (List.mem_filter.mp hx).2)
        have hcfg : Nonempty (InsepCfg F) := by
          cases hDcov Abar (List.mem_cons_self ..) with
          | inl hAb1 =>
            have hN2 : N ∈ D2 := by
              cases hDcov N (List.mem_cons_of_mem _ hN_U) with
              | inl hN1 => exact False.elim (match hD1c N hN1 Abar hAb1 with | Or.inl h => hNAbar.1 h | Or.inr h => hNAbar.2 h)
              | inr hN2 => exact hN2
            have hNne : N ≠ Abar := inc_ne hNAbar
            exact hbuild_cfg Abar N D1' D2' hAbar hN_U hNAbar hA'N
              (fun x hx y hy => hD1c x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
              (fun x hx y hy => hD2c x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
              hD1U hD2U
              (fun x hx => by
                have hne : x ≠ Abar := fun e => by
                  subst e; obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
                  exact (hAm.2.2.1 a' ha' x hAbar (fun e' => hs.2 (e' ▸ rfl))).1 hs.1
                cases hDcov x (List.mem_cons_of_mem _ hx) with
                | inl h1 => exact Or.inl (List.mem_filter.mpr ⟨h1, decide_eq_true hne⟩)
                | inr h2 => exact Or.inr (List.mem_filter.mpr ⟨h2, decide_eq_true hne⟩))
              (fun x hx => match hD1c Abar hAb1 x (List.mem_filter.mp hx).1 with
                | Or.inl h => h
                | Or.inr h => False.elim (by
                  obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp (hD1U x hx)).2
                  have hss' := ssub_of_ssub_of_sub hs h
                  exact (hAm.2.2.1 a' ha' Abar hAbar (fun e => hss'.2 (e ▸ rfl))).1 hss'.1))
              (List.mem_filter.mpr ⟨hN2, decide_eq_true hNne⟩)
              (fun x hx => hU_ge_N x (hD2U x hx))
          | inr hAb2 =>
            have hN1 : N ∈ D1 := by
              cases hDcov N (List.mem_cons_of_mem _ hN_U) with
              | inl hN1 => exact hN1
              | inr hN2 => exact False.elim (match hD2c N hN2 Abar hAb2 with | Or.inl h => hNAbar.1 h | Or.inr h => hNAbar.2 h)
            have hNne : N ≠ Abar := inc_ne hNAbar
            exact hbuild_cfg Abar N D2' D1' hAbar hN_U hNAbar hA'N
              (fun x hx y hy => hD2c x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
              (fun x hx y hy => hD1c x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
              hD2U hD1U
              (fun x hx => by
                have hne : x ≠ Abar := fun e => by
                  subst e; obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
                  exact (hAm.2.2.1 a' ha' x hAbar (fun e' => hs.2 (e' ▸ rfl))).1 hs.1
                cases hDcov x (List.mem_cons_of_mem _ hx) with
                | inl h1 => exact Or.inr (List.mem_filter.mpr ⟨h1, decide_eq_true hne⟩)
                | inr h2 => exact Or.inl (List.mem_filter.mpr ⟨h2, decide_eq_true hne⟩))
              (fun x hx => match hD2c Abar hAb2 x (List.mem_filter.mp hx).1 with
                | Or.inl h => h
                | Or.inr h => False.elim (by
                  obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp (hD2U x hx)).2
                  have hss' := ssub_of_ssub_of_sub hs h
                  exact (hAm.2.2.1 a' ha' Abar hAbar (fun e => hss'.2 (e ▸ rfl))).1 hss'.1))
              (List.mem_filter.mpr ⟨hN1, decide_eq_true hNne⟩)
              (fun x hx => hU_ge_N x (hD1U x hx))
        obtain ⟨C⟩ := hcfg
        exact inseparable_cfg_ge_n_add_2 hsat hinsep C
    | cons Y rest2 =>
      cases rest2 with
      | nil =>
        -- CASE I: |S| = 2, S = {N, Y}!
        have hN_U : N ∈ U := (List.mem_filter.mp (hms ▸ List.mem_cons_self ..)).1
        have hY_U : Y ∈ U := (List.mem_filter.mp (hms ▸ List.mem_cons_of_mem N (List.mem_cons_self ..))).1
        have hNY_ne : N ≠ Y := fun e => (List.nodup_cons.mp (hms ▸ hmins_nd)).1 (e ▸ List.mem_cons_self ..)
        have hNY_inc : inc N Y := hmins_anti N (hms ▸ List.mem_cons_self ..) Y (hms ▸ List.mem_cons_of_mem N (List.mem_cons_self ..)) hNY_ne
        have hU_ge : ∀ x ∈ U, sub N x ∨ sub Y x := fun x hx => by
          obtain ⟨m, hmU, hmx, hmmin⟩ := hminU_ex x hx
          have hm : m ∈ mins := List.mem_filter.mpr ⟨hmU, decide_eq_true hmmin⟩
          rw [hms] at hm
          rcases List.mem_cons.mp hm with rfl | h1
          · exact Or.inl hmx
          · exact Or.inr (List.mem_singleton.mp h1 ▸ hmx)
        -- Find Abar ∈ A not below both N and Y (else N ∩ Y is a separator)!
        have hex_Ab : ∃ a ∈ A, ¬ (sub a N ∧ sub a Y) := by
          by_cases hh : ∃ a ∈ A, ¬ (sub a N ∧ sub a Y)
          · exact hh
          · exfalso
            let S : SetN n := sInter N Y
            have hS_ne : S ≠ sEmpty n := by
              obtain ⟨a, ha, hs⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
              have haY : sub a Y := by
                have hboth : sub a N ∧ sub a Y := by
                  by_cases h : sub a N ∧ sub a Y
                  · exact h
                  · exact False.elim (hh ⟨a, ha, h⟩)
                exact hboth.2
              have hane : a ≠ sEmpty n := by
                cases hA : A with
                | nil => rw [hA] at hAl; simp at hAl
                | cons a1 r1 =>
                  cases r1 with
                  | nil => rw [hA] at hAl; simp at hAl
                  | cons a2 _ =>
                    by_cases he : a = a1
                    · exact he ▸ ne_empty_of_inc (hAm.2.2.1 a1 (hA ▸ List.mem_cons_self ..) a2 (hA ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
                        (fun e => (List.nodup_cons.mp (hA ▸ hAm.1)).1 (e ▸ List.mem_cons_self ..)))
                    · exact ne_empty_of_inc (hAm.2.2.1 a ha a1 (hA ▸ List.mem_cons_self ..) he)
              obtain ⟨k, _, hk⟩ := ssub_exists (show ssub (sEmpty n) a from ⟨sub_empty a, hane.symm⟩)
              exact ne_empty_of_true (i := k) (by simp [S, sInter, hs.1 k hk, haY k hk])
            have hS_full : S ≠ sFull n := by
              obtain ⟨k, hNk, hYk⟩ := not_sub_exists hNY_inc.1
              exact ne_full_of_false (i := k) (by simp [S, sInter, hYk])
            apply hinsep S
            refine ⟨hS_ne, hS_full, fun Z hZF => ?_⟩
            by_cases hZU : Z ∈ U
            · cases hU_ge Z hZU with
              | inl h => exact Or.inl (fun k hk => h k (by simp [S, sInter] at hk; exact hk.1))
              | inr h => exact Or.inl (fun k hk => h k (by simp [S, sInter] at hk; exact hk.2))
            · obtain ⟨a, ha, hc⟩ := hAm.2.2.2 Z hZF
              have ⟨haN, haY⟩ : sub a N ∧ sub a Y := by
                by_cases h : sub a N ∧ sub a Y; exact h; exact False.elim (hh ⟨a, ha, h⟩)
              have haS : sub a S := fun k hk => by simp [S, sInter, haN k hk, haY k hk]
              cases hc with
              | inl hZa => exact Or.inr (sub_trans hZa haS)
              | inr haZ =>
                cases eq_or_ssub_of_sub haZ with
                | inl e => exact Or.inr (e ▸ haS)
                | inr hs => exact False.elim (hZU (List.mem_filter.mpr ⟨hZF, decide_eq_true ⟨a, ha, hs⟩⟩))
        obtain ⟨Abar, hAbar, hnotboth⟩ := hex_Ab
        have hcomp_one : ∀ (X1 X2 : SetN n), X1 ∈ U → X2 ∈ U → inc X1 X2 →
            (∀ x ∈ U, sub X1 x ∨ sub X2 x) → ssub Abar X1 → inc X2 Abar →
            Nonempty (InsepCfg F) := by
          intro X1 X2 hX1U hX2U h12 hUge' hAb1 h2Ab
          have hA'2 : ∀ a ∈ A, a ≠ Abar → ssub a X2 := fun a ha hne => by
            cases inc_or_comp a X2 with
            | inl hc =>
              cases hc with
              | inl h =>
                refine ⟨h, fun e => ?_⟩
                obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hX2U).2
                exact (hAm.2.2.1 a' ha' a ha (fun eq => hs.2 (eq ▸ e ▸ rfl))).1 (e ▸ hs.1)
              | inr h =>
                obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hX2U).2
                have hss' := ssub_of_ssub_of_sub hs h
                exact False.elim ((hAm.2.2.1 a' ha' a ha (fun e => hss'.2 (e ▸ rfl))).1 hss'.1)
            | inr hi =>
              exfalso
              have hnd3 : [a, Abar, X2].Nodup := by
                refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton X2⟩⟩
                · intro hm; rcases List.mem_cons.mp hm with rfl | h1
                  · exact hne rfl
                  · rcases List.mem_cons.mp h1 with rfl | h2; exact inc_ne hi rfl; cases h2
                · intro hm; rcases List.mem_cons.mp hm with rfl | h1; exact inc_ne (inc_symm h2Ab) rfl; cases h1
              have hsub3 : ∀ x ∈ [a, Abar, X2], x ∈ A ∨ x ∈ U := fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h1; exact Or.inl ha
                rcases List.mem_cons.mp h1 with rfl | h2; exact Or.inl hAbar
                rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hX2U; cases h3
              have hanti3 : IsAntichain [a, Abar, X2] := by
                intro p hp q hq hneq
                rcases List.mem_cons.mp hp with rfl | hp1 <;> rcases List.mem_cons.mp hq with rfl | hq1
                · exact False.elim (hneq rfl)
                · rcases List.mem_cons.mp hq1 with rfl | hq2; exact hAm.2.2.1 p ha q hAbar hneq; rcases List.mem_cons.mp hq2 with rfl | h; exact hi; cases h
                · rcases List.mem_cons.mp hp1 with rfl | hp2; exact hAm.2.2.1 p hAbar q ha hneq; rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hi; cases h
                · rcases List.mem_cons.mp hp1 with rfl | hp2 <;> rcases List.mem_cons.mp hq1 with rfl | hq2
                  · exact False.elim (hneq rfl)
                  · rcases List.mem_cons.mp hq2 with rfl | h; exact inc_symm h2Ab; cases h
                  · rcases List.mem_cons.mp hp2 with rfl | h; exact h2Ab; cases h
                  · rcases List.mem_cons.mp hp2 with rfl | h <;> rcases List.mem_cons.mp hq2 with rfl | h'
                    · exact False.elim (hneq rfl)
                    · cases h'
                    · cases h
                    · cases h
              have hXA := lemma_antichain hsat.1 hAm hAl hAmin hnd3 hsub3 hanti3 (by simp) X2
                (List.mem_cons_of_mem a (List.mem_cons_of_mem Abar (List.mem_cons_self ..)))
              obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hX2U).2
              exact (hAm.2.2.1 a' ha' X2 hXA (fun e => hs.2 (e ▸ rfl))).1 hs.1
          obtain ⟨D1, D2, hD1c, hD2c, hD1s, hD2s, hDcov⟩ := two_chains_of_a3Free U hUa3
          have hge_of_in : ∀ (D : List (SetN n)) (X : SetN n), IsChain D → (∀ z ∈ D, z ∈ U) →
              X ∈ D → (∀ z ∈ U, ¬ ssub z X) → ∀ z ∈ D, sub X z := fun D X hDc hDsub hXD hXmin z hz =>
            match hDc X hXD z hz with
            | Or.inl h => h
            | Or.inr h => by
              cases eq_or_ssub_of_sub h with
              | inl e => exact e ▸ sub_refl _
              | inr hs => exact False.elim (hXmin z (hDsub z hz) hs)
          have hX1min : ∀ z ∈ U, ¬ ssub z X1 := fun z hz hss => by
            cases hUge' z hz with
            | inl h => exact hss.2 (sub_antisymm hss.1 h)
            | inr h => exact h12.2 (sub_trans h hss.1)
          have hX2min : ∀ z ∈ U, ¬ ssub z X2 := fun z hz hss => by
            cases hUge' z hz with
            | inl h => exact h12.1 (sub_trans h hss.1)
            | inr h => exact hss.2 (sub_antisymm hss.1 h)
          cases hDcov X1 hX1U with
          | inl h1 =>
            have h2 : X2 ∈ D2 := by
              cases hDcov X2 hX2U with
              | inl h => exact False.elim (match hD1c X1 h1 X2 h with | Or.inl h' => h12.1 h' | Or.inr h' => h12.2 h')
              | inr h => exact h
            exact hbuild_cfg Abar X2 D1 D2 hAbar hX2U h2Ab hA'2 hD1c hD2c hD1s hD2s hDcov
              (fun z hz => sub_trans hAb1.1 (hge_of_in D1 X1 hD1c hD1s h1 hX1min z hz))
              h2 (hge_of_in D2 X2 hD2c hD2s h2 hX2min)
          | inr h1 =>
            have h2 : X2 ∈ D1 := by
              cases hDcov X2 hX2U with
              | inl h => exact h
              | inr h => exact False.elim (match hD2c X1 h1 X2 h with | Or.inl h' => h12.1 h' | Or.inr h' => h12.2 h')
            exact hbuild_cfg Abar X2 D2 D1 hAbar hX2U h2Ab hA'2 hD2c hD1c hD2s hD1s (fun x hx => (hDcov x hx).symm)
              (fun z hz => sub_trans hAb1.1 (hge_of_in D2 X1 hD2c hD2s h1 hX1min z hz))
              h2 (hge_of_in D1 X2 hD1c hD1s h2 hX2min)
        -- Split: is Abar below N or below Y? (Must be below at least one! Wait: if below neither, pick a0 below N and use Case 1!)
        have hinc_of_not_sub : ∀ X, X ∈ U → ¬ sub Abar X → inc X Abar := fun X hXU hnot =>
          ⟨fun h => by
            obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hXU).2
            have hss' := ssub_of_ssub_of_sub hs h
            exact (hAm.2.2.1 a' ha' Abar hAbar (fun e => hss'.2 (e ▸ rfl))).1 hss'.1, hnot⟩
        have hcfg : Nonempty (InsepCfg F) := by
          by_cases h1 : sub Abar N
          · have h2 : ¬ sub Abar Y := fun hy => hnotboth ⟨h1, hy⟩
            exact hcomp_one N Y hN_U hY_U hNY_inc hU_ge ⟨h1, fun e => (of_decide_eq_true (List.mem_filter.mp hN_U).2) |> fun ⟨a', ha', hs⟩ => (hAm.2.2.1 a' ha' Abar hAbar (fun eq => hs.2 (eq ▸ e ▸ rfl))).1 (e ▸ hs.1)⟩ (hinc_of_not_sub Y hY_U h2)
          · by_cases h2 : sub Abar Y
            · exact hcomp_one Y N hY_U hN_U (inc_symm hNY_inc) (fun x hx => (hU_ge x hx).symm)
                ⟨h2, fun e => (of_decide_eq_true (List.mem_filter.mp hY_U).2) |> fun ⟨a', ha', hs⟩ => (hAm.2.2.1 a' ha' Abar hAbar (fun eq => hs.2 (eq ▸ e ▸ rfl))).1 (e ▸ hs.1)⟩ (hinc_of_not_sub N hN_U h1)
            · -- Abar is incomparable to both N and Y! Then {Abar, N, Y} is an A3 in A ∪ U containing N, Y ∈ U, contradicting lemma_antichain!
              exfalso
              have hNinc := hinc_of_not_sub N hN_U h1
              have hYinc := hinc_of_not_sub Y hY_U h2
              have hnd3 : [Abar, N, Y].Nodup := by
                refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton Y⟩⟩
                · intro hm; rcases List.mem_cons.mp hm with rfl | h'
                  · exact inc_ne hNinc rfl
                  · rcases List.mem_cons.mp h' with rfl | h''; exact inc_ne hYinc rfl; cases h''
                · intro hm; rcases List.mem_cons.mp hm with rfl | h'; exact hNY_ne rfl; cases h'
              have hsub3 : ∀ x ∈ [Abar, N, Y], x ∈ A ∨ x ∈ U := fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h'; exact Or.inl hAbar
                rcases List.mem_cons.mp h' with rfl | h''; exact Or.inr hN_U
                rcases List.mem_cons.mp h'' with rfl | h'''; exact Or.inr hY_U; cases h'''
              have hanti3 : IsAntichain [Abar, N, Y] := by
                intro p hp q hq hneq
                rcases List.mem_cons.mp hp with rfl | hp1 <;> rcases List.mem_cons.mp hq with rfl | hq1
                · exact False.elim (hneq rfl)
                · rcases List.mem_cons.mp hq1 with rfl | hq2; exact inc_symm hNinc; rcases List.mem_cons.mp hq2 with rfl | h; exact inc_symm hYinc; cases h
                · rcases List.mem_cons.mp hp1 with rfl | hp2; exact hNinc; rcases List.mem_cons.mp hp2 with rfl | h; exact hYinc; cases h
                · rcases List.mem_cons.mp hp1 with rfl | hp2 <;> rcases List.mem_cons.mp hq1 with rfl | hq2
                  · exact False.elim (hneq rfl)
                  · rcases List.mem_cons.mp hq2 with rfl | h; exact hNY_inc; cases h
                  · rcases List.mem_cons.mp hp2 with rfl | h; exact inc_symm hNY_inc; cases h
                  · rcases List.mem_cons.mp hp2 with rfl | h <;> rcases List.mem_cons.mp hq2 with rfl | h'
                    · exact False.elim (hneq rfl)
                    · cases h'
                    · cases h
                    · cases h
              have hNA := lemma_antichain hsat.1 hAm hAl hAmin hnd3 hsub3 hanti3 (by simp) N (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              obtain ⟨a', ha', hs⟩ := of_decide_eq_true (List.mem_filter.mp hN_U).2
              exact (hAm.2.2.1 a' ha' N hNA (fun e => hs.2 (e ▸ rfl))).1 hs.1
        obtain ⟨C⟩ := hcfg
        exact inseparable_cfg_ge_n_add_2 hsat hinsep C
      | cons _ _ =>
        rw [hms] at hmins_le2; simp at hmins_le2

-- Base case n = 2: any Vhat-saturated family on Fin 2 has length 4 = 2 + 2.
theorem sat_VHat_n2 {F : List (SetN 2)} (hsat : VHatSat F) : 4 ≤ F.length := by
  have hall : ∀ X : SetN 2, X ∈ F := by
    intro X
    by_cases hX : X ∈ F
    · exact hX
    · exfalso
      have hcard_le : ∀ Y : SetN 2, sCard Y ≤ 2 := sCard_le_n
      have h3 : ∀ a b c d : SetN 2, ¬ isVHat a b c d := by
        intro a b c d hv
        have hda := hv.2.1
        have hbc := hv.1.2.2
        have h1 : 1 ≤ sCard a := by
          by_cases hz : sCard a = 0; exact False.elim (ne_empty_of_inc (inc_symm hda) (sCard_eq_zero_iff.mp hz)); omega
        have h2 := sCard_lt_of_ssub hv.1.1
        have h3' := sCard_le_n b
        have h4 : b = sFull 2 := by
          have hb2 : sCard b = 2 := by omega
          apply sExt; intro k
          by_cases hk : b k = true
          · exact hk
          · exfalso; have hbf : b k = false := by cases hv' : b k <;> simp_all
            have hlt := countP_lt (p := fun m => b m) (q := fun _ => true) (fun _ _ _ => rfl) (List.mem_finRange k) hbf rfl
            change sCard b < sCard (sFull 2) at hlt; rw [sCard_full] at hlt; omega
        exact ne_full_of_inc (inc_symm hv.2.2.1) h4
      rcases vhat_of_add hsat.2.1 hsat.2.2 hX with ⟨b, _, c, _, d, _, hv⟩ | ⟨a, _, c, _, d, _, hv⟩ | ⟨a, _, b, _, c, _, hv⟩
      · exact h3 X b c d hv
      · exact h3 a X c d hv
      · exact h3 a b c X hv
  let e0 : SetN 2 := fun _ => false
  let e1 : SetN 2 := fun k => decide (k.val = 0)
  let e2 : SetN 2 := fun k => decide (k.val = 1)
  let e3 : SetN 2 := fun _ => true
  have hnd : [e0, e1, e2, e3].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton _⟩⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with h | h
      · have := congrFun h ⟨0, by omega⟩; simp [e0, e1] at this
      · rcases List.mem_cons.mp h with h | h
        · have := congrFun h ⟨1, by omega⟩; simp [e0, e2] at this
        · rcases List.mem_cons.mp h with h | h
          · have := congrFun h ⟨0, by omega⟩; simp [e0, e3] at this
          · cases h
    · intro hm; rcases List.mem_cons.mp hm with h | h
      · have := congrFun h ⟨0, by omega⟩; simp [e1, e2] at this
      · rcases List.mem_cons.mp h with h | h
        · have := congrFun h ⟨1, by omega⟩; simp [e1, e3] at this
        · cases h
    · intro hm; rcases List.mem_cons.mp hm with h | h
      · have := congrFun h ⟨0, by omega⟩; simp [e2, e3] at this
      · cases h
  exact length_le_of_subset_nodup hnd (fun X _ => hall X)

-- Base case n = 1: any Vhat-saturated family on Fin 1 has length 2.
theorem sat_VHat_n1 {F : List (SetN 1)} (hsat : VHatSat F) : 2 ≤ F.length := by
  have ⟨he, hf⟩ := lemma_empty_full_mem hsat
  have hne : sEmpty 1 ≠ sFull 1 := empty_ne_full (by omega)
  have hnd : [sEmpty 1, sFull 1].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h), nodup_singleton _⟩
  exact length_le_of_subset_nodup hnd (fun X hX => by
    rcases List.mem_cons.mp hX with rfl | h1
    · exact he
    · exact List.mem_singleton.mp h1 ▸ hf)

-- Exact main theorems!
theorem sat_VHat_ge_n_add_2 {n : Nat} {F : List (SetN n)} (hn : 2 ≤ n) (hsat : VHatSat F) :
    n + 2 ≤ F.length := by
  suffices h : ∀ k : Nat, ∀ m : Nat, m ≤ k → 2 ≤ m → ∀ G : List (SetN m), VHatSat G → m + 2 ≤ G.length by
    exact h n n (Nat.le_refl _) hn F hsat
  intro k; induction k with
  | zero => intro m hle hm; omega
  | succ k ih =>
    intro m hle hm G hG
    by_cases hm2 : m = 2
    · subst hm2; exact sat_VHat_n2 hG
    · have hm3 : 3 ≤ m := by omega
      by_cases ha3 : IsA3Free G
      · exact a3Free_vhatSat_ge_n_add_2 hm3 hG ha3
      · by_cases hinsep : IsInseparable G
        · exact inseparable_ge_n_add_2 hm3 hG hinsep ha3
        · -- Separable! Pick separator S with ∅ ⊂ S ⊂ [m], split G into low (on Fin |S|) and high (on Fin (m - |S|))!
          have hexS : ∃ S : SetN m, IsSeparator G S := by
            by_cases hh : ∃ S : SetN m, IsSeparator G S
            · exact hh
            · exfalso; apply hinsep; intro S hS; exact hh ⟨S, hS⟩
          obtain ⟨S, hSne, hSfull, hScomp⟩ := hexS
          have hS_mem : S ∈ G := by
            by_cases hmS : S ∈ G
            · exact hmS
            · exfalso
              rcases vhat_of_add hG.2.1 hG.2.2 hmS with ⟨_, _, _, _, d, hd, hv⟩ | ⟨_, _, _, _, d, hd, hv⟩ | ⟨a, ha, _, _, _, _, hv⟩
              · cases hScomp d hd with | inl h => exact hv.2.1.2 h | inr h => exact hv.2.1.1 h
              · cases hScomp d hd with | inl h => exact hv.2.2.1.2 h | inr h => exact hv.2.2.1.1 h
              · cases hScomp a ha with | inl h => exact hv.2.1.1 h | inr h => exact hv.2.1.2 h
          let s := sCard S
          have hs_pos : 1 ≤ s := by
            by_cases hz : s = 0; exact False.elim (hSne (sCard_eq_zero_iff.mp hz)); omega
          have hs_lt : s < m := by
            obtain ⟨i, hi⟩ := ssub_exists (show ssub S (sFull m) from ⟨sub_full S, hSfull⟩)
            have := countP_lt (p := fun j => S j) (q := fun _ => true) (fun _ _ _ => rfl) (List.mem_finRange i) hi.1 rfl
            change s < sCard (sFull m) at this; rw [sCard_full] at this; exact this
          -- Build low list (on Fin s) and high list (on Fin (m - s)) via coordinate lists!
          let Strue := (List.finRange m).filter (fun i => S i)
          let Sfalse := (List.finRange m).filter (fun i => Bool.not (S i))
          have hSt_nd : Strue.Nodup := nodup_filter_ok _ (List.nodup_finRange m)
          have hSf_nd : Sfalse.Nodup := nodup_filter_ok _ (List.nodup_finRange m)
          have hSt_len : Strue.length = s := memList_length_eq_sCard S
          have hSf_len : Sfalse.length = m - s := by
            have hcl := complList_length S
            change Sfalse.length + s = m at hcl; omega
          let embedLow : SetN s → SetN m := fun A j =>
            if h : j ∈ Strue then A ⟨Strue.idxOf j, by
              have := List.idxOf_lt_length_of_mem h; omega⟩ else false
          let projLow : SetN m → SetN s := fun X i => X (Strue[i.val]'(by omega))
          let embedHigh : SetN (m - s) → SetN m := fun B j =>
            if h : j ∈ Sfalse then B ⟨Sfalse.idxOf j, by
              have := List.idxOf_lt_length_of_mem h; omega⟩ else true
          let projHigh : SetN m → SetN (m - s) := fun X i => X (Sfalse[i.val]'(by omega))
          have hidx_get : ∀ (l : List (Fin m)) (hnd : l.Nodup) (i : Nat) (hi : i < l.length),
              l.idxOf (l[i]'hi) = i := by
            intro l hnd; induction l with
            | nil => intro i hi; simp at hi
            | cons a as ih' =>
              intro i hi
              have ⟨han, has⟩ := List.nodup_cons.mp hnd
              cases i with
              | zero => simp
              | succ j =>
                simp only [List.getElem_cons_succ, List.idxOf_cons]
                have hne : a ≠ as[j]'(by simp at hi; omega) := fun e => han (e ▸ List.getElem_mem ..)
                have hbeq : (a == as[j]'(by simp at hi; omega)) = false := by
                  cases h : a == as[j]'(by simp at hi; omega)
                  · rfl
                  · exact False.elim (hne (eq_of_beq h))
                simp [hbeq]; exact ih' has j (by simp at hi; omega)
          have hproj_embed_low : ∀ A : SetN s, projLow (embedLow A) = A := by
            intro A; apply sExt; intro i
            have hi : i.val < Strue.length := by omega
            have hm : Strue[i.val]'hi ∈ Strue := List.getElem_mem hi
            simp only [projLow, embedLow, dite_eq_left hm, hidx_get Strue hSt_nd i.val hi]
          have hembed_proj_low : ∀ X : SetN m, sub X S → embedLow (projLow X) = X := by
            intro X hXS; apply sExt; intro j
            by_cases hj : j ∈ Strue
            · simp only [embedLow, projLow, dite_eq_left hj, List.getElem_idxOf]
            · simp only [embedLow, dite_eq_right hj]
              cases hXj : X j
              · rfl
              · exact False.elim (hj (List.mem_filter.mpr ⟨List.mem_finRange j, hXS j hXj⟩))
          have hproj_embed_high : ∀ B : SetN (m - s), projHigh (embedHigh B) = B := by
            intro B; apply sExt; intro i
            have hi : i.val < Sfalse.length := by omega
            have hm : Sfalse[i.val]'hi ∈ Sfalse := List.getElem_mem hi
            simp only [projHigh, embedHigh, dite_eq_left hm, hidx_get Sfalse hSf_nd i.val hi]
          have hembed_proj_high : ∀ X : SetN m, sub S X → embedHigh (projHigh X) = X := by
            intro X hSX; apply sExt; intro j
            by_cases hj : j ∈ Sfalse
            · simp only [embedHigh, projHigh, dite_eq_left hj, List.getElem_idxOf]
            · simp only [embedHigh, dite_eq_right hj]
              have hSj : S j = true := by
                cases h : S j
                · exact False.elim (hj (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h]⟩))
                · rfl
              exact (hSX j hSj).symm
          have hsub_low_iff : ∀ X Y : SetN m, sub X S → sub Y S → (sub (projLow X) (projLow Y) ↔ sub X Y) := by
            intro X Y hXS hYS
            constructor
            · intro h j hj
              have hjm : j ∈ Strue := List.mem_filter.mpr ⟨List.mem_finRange j, hXS j hj⟩
              have hi : Strue.idxOf j < s := by have := List.idxOf_lt_length_of_mem hjm; omega
              have hval := h ⟨Strue.idxOf j, hi⟩ (by simp [projLow, List.getElem_idxOf, hj])
              simpa [projLow, List.getElem_idxOf] using hval
            · intro h i hi; exact h _ hi
          have hsub_high_iff : ∀ X Y : SetN m, sub S X → sub S Y → (sub (projHigh X) (projHigh Y) ↔ sub X Y) := by
            intro X Y hSX hSY
            constructor
            · intro h j hj
              by_cases hjm : j ∈ Sfalse
              · have hi : Sfalse.idxOf j < m - s := by have := List.idxOf_lt_length_of_mem hjm; omega
                have hval := h ⟨Sfalse.idxOf j, hi⟩ (by simp [projHigh, List.getElem_idxOf, hj])
                simpa [projHigh, List.getElem_idxOf] using hval
              · have hSj : S j = true := by
                  cases hv : S j
                  · exact False.elim (hjm (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hv]⟩))
                  · rfl
                exact hSY j hSj
            · intro h i hi; exact h _ hi
          let Glow := (G.filter (fun X => decide (sub X S))).map projLow
          let Ghigh := (G.filter (fun X => decide (sub S X))).map projHigh
          have hlow_sat : VHatSat Glow := by
            refine ⟨?_, ?_, ?_⟩
            · have hnd_f := nodup_filter_ok (fun X => decide (sub X S)) hG.1
              have hinj_f : ∀ x ∈ G.filter (fun X => decide (sub X S)),
                  ∀ y ∈ G.filter (fun X => decide (sub X S)), projLow x = projLow y → x = y := by
                intro x hx y hy heq
                have hxS := of_decide_eq_true (List.mem_filter.mp hx).2
                have hyS := of_decide_eq_true (List.mem_filter.mp hy).2
                rw [← hembed_proj_low x hxS, ← hembed_proj_low y hyS, heq]
              suffices h : ∀ l : List (SetN m), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, projLow x = projLow y → x = y) → (l.map projLow).Nodup from
                h _ hnd_f hinj_f
              intro l hl hinj'; induction l with
              | nil => exact List.nodup_nil
              | cons a as ihl =>
                have ⟨han, has⟩ := List.nodup_cons.mp hl
                refine List.nodup_cons.mpr ⟨?_, ihl has (fun x hx y hy => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
                intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
                exact han (hinj' x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
            · intro a ha b hb c hc d hd hv
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
              obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
              obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
              have haS := of_decide_eq_true (List.mem_filter.mp ha').2
              have hbS := of_decide_eq_true (List.mem_filter.mp hb').2
              have hcS := of_decide_eq_true (List.mem_filter.mp hc').2
              have hdS := of_decide_eq_true (List.mem_filter.mp hd').2
              have hne_iff : ∀ X Y, sub X S → sub Y S → (projLow X ≠ projLow Y ↔ X ≠ Y) := fun X Y hX hY =>
                ⟨fun h e => h (e ▸ rfl), fun h e => h (by rw [← hembed_proj_low X hX, ← hembed_proj_low Y hY, e])⟩
              exact hG.2.1 a' (List.mem_filter.mp ha').1 b' (List.mem_filter.mp hb').1
                c' (List.mem_filter.mp hc').1 d' (List.mem_filter.mp hd').1
                ⟨⟨⟨(hsub_low_iff _ _ haS hbS).mp hv.1.1.1, (hne_iff _ _ haS hbS).mp hv.1.1.2⟩,
                  ⟨(hsub_low_iff _ _ haS hcS).mp hv.1.2.1.1, (hne_iff _ _ haS hcS).mp hv.1.2.1.2⟩,
                  ⟨fun hs' => hv.1.2.2.1 ((hsub_low_iff _ _ hbS hcS).mpr hs'),
                   fun hs' => hv.1.2.2.2 ((hsub_low_iff _ _ hcS hbS).mpr hs')⟩⟩,
                 ⟨fun hs' => hv.2.1.1 ((hsub_low_iff _ _ hdS haS).mpr hs'),
                  fun hs' => hv.2.1.2 ((hsub_low_iff _ _ haS hdS).mpr hs')⟩,
                 ⟨fun hs' => hv.2.2.1.1 ((hsub_low_iff _ _ hdS hbS).mpr hs'),
                  fun hs' => hv.2.2.1.2 ((hsub_low_iff _ _ hbS hdS).mpr hs')⟩,
                 ⟨fun hs' => hv.2.2.2.1 ((hsub_low_iff _ _ hdS hcS).mpr hs'),
                  fun hs' => hv.2.2.2.2 ((hsub_low_iff _ _ hcS hdS).mpr hs')⟩⟩
            · intro A hA hfr
              let X := embedLow A
              have hXS : sub X S := by
                intro j hj; simp only [X, embedLow] at hj
                by_cases hjm : j ∈ Strue
                · exact (List.mem_filter.mp hjm).2
                · simp [hjm] at hj
              have hX_not : X ∉ G := fun hm =>
                hA (List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hm, decide_eq_true hXS⟩, hproj_embed_low A⟩)
              -- Every element in a Vhat of X :: G lies below S!
              have hall_below : ∀ a b c d : SetN m, isVHat a b c d →
                  (a = X ∨ b = X ∨ c = X ∨ d = X) →
                  (a = X ∨ a ∈ G) → (b = X ∨ b ∈ G) → (c = X ∨ c ∈ G) → (d = X ∨ d ∈ G) →
                  sub a S ∧ sub b S ∧ sub c S ∧ sub d S := by
                intro a b c d hv hpos ha hb hc hd
                have hcompS : ∀ z, z = X ∨ z ∈ G → comp S z := fun z hz => by
                  cases hz with | inl e => exact Or.inr (e ▸ hXS) | inr hg => exact hScomp z hg
                have hbelow_d : ∀ u, u = X ∨ u ∈ G → inc d u → sub d S → sub u S := fun u hu hdu hdS => by
                  cases hcompS u hu with | inl hSu => exact False.elim (hdu.1 (sub_trans hdS hSu)) | inr huS => exact huS
                have hnot_above : ∀ u v, u = X ∨ u ∈ G → v = X ∨ v ∈ G → inc u v → sub u S → sub v S :=
                  fun u v _ hv' huv huS => by
                    cases hcompS v hv' with | inl hSv => exact False.elim (huv.1 (sub_trans huS hSv)) | inr hvS => exact hvS
                rcases hpos with rfl | rfl | rfl | rfl
                · have hdS := hnot_above X d (Or.inl rfl) hd (inc_symm hv.2.1) hXS
                  have hbS := hnot_above d b hd hb hv.2.2.1 hdS
                  have hcS := hnot_above d c hd hc hv.2.2.2 hdS
                  exact ⟨hXS, hbS, hcS, hdS⟩
                · have hdS := hnot_above X d (Or.inl rfl) hd (inc_symm hv.2.2.1) hXS
                  have haS := hnot_above d a hd ha hv.2.1 hdS
                  have hcS := hnot_above d c hd hc hv.2.2.2 hdS
                  exact ⟨haS, hXS, hcS, hdS⟩
                · have hdS := hnot_above X d (Or.inl rfl) hd (inc_symm hv.2.2.2) hXS
                  have haS := hnot_above d a hd ha hv.2.1 hdS
                  have hbS := hnot_above d b hd hb hv.2.2.1 hdS
                  exact ⟨haS, hbS, hXS, hdS⟩
                · have haS := hnot_above X a (Or.inl rfl) ha hv.2.1 hXS
                  have hbS := hnot_above X b (Or.inl rfl) hb hv.2.2.1 hXS
                  have hcS := hnot_above X c (Or.inl rfl) hc hv.2.2.2 hXS
                  exact ⟨haS, hbS, hcS, hXS⟩
              have hmem_gl : ∀ z, sub z S → (z = X ∨ z ∈ G) → projLow z ∈ A :: Glow := fun z hzS hz => by
                cases hz with
                | inl e => subst e; exact List.mem_cons.mpr (Or.inl (hproj_embed_low A))
                | inr hg => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hg, decide_eq_true hzS⟩, rfl⟩)
              have hmap_hv : ∀ a b c d : SetN m, isVHat a b c d → sub a S → sub b S → sub c S → sub d S →
                  isVHat (projLow a) (projLow b) (projLow c) (projLow d) := by
                intro a b c d hv haS hbS hcS hdS
                have hne_iff : ∀ u v, sub u S → sub v S → u ≠ v → projLow u ≠ projLow v := fun u v hu hv' hne e =>
                  hne (by rw [← hembed_proj_low u hu, ← hembed_proj_low v hv', e])
                exact ⟨⟨⟨(hsub_low_iff _ _ haS hbS).mpr hv.1.1.1, hne_iff _ _ haS hbS hv.1.1.2⟩,
                        ⟨(hsub_low_iff _ _ haS hcS).mpr hv.1.2.1.1, hne_iff _ _ haS hcS hv.1.2.1.2⟩,
                        ⟨fun h => hv.1.2.2.1 ((hsub_low_iff _ _ hbS hcS).mp h), fun h => hv.1.2.2.2 ((hsub_low_iff _ _ hcS hbS).mp h)⟩⟩,
                       ⟨fun h => hv.2.1.1 ((hsub_low_iff _ _ hdS haS).mp h), fun h => hv.2.1.2 ((hsub_low_iff _ _ haS hdS).mp h)⟩,
                       ⟨fun h => hv.2.2.1.1 ((hsub_low_iff _ _ hdS hbS).mp h), fun h => hv.2.2.1.2 ((hsub_low_iff _ _ hbS hdS).mp h)⟩,
                       ⟨fun h => hv.2.2.2.1 ((hsub_low_iff _ _ hdS hcS).mp h), fun h => hv.2.2.2.2 ((hsub_low_iff _ _ hcS hdS).mp h)⟩⟩
              rcases vhat_of_add hG.2.1 hG.2.2 hX_not with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
              · have ⟨h1, h2, h3, h4⟩ := hall_below X b c d hv (Or.inl rfl) (Or.inl rfl) (Or.inr hb) (Or.inr hc) (Or.inr hd)
                exact hfr _ (hmem_gl X h1 (Or.inl rfl)) _ (hmem_gl b h2 (Or.inr hb)) _ (hmem_gl c h3 (Or.inr hc)) _ (hmem_gl d h4 (Or.inr hd)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
              · have ⟨h1, h2, h3, h4⟩ := hall_below a X c d hv (Or.inr (Or.inl rfl)) (Or.inr ha) (Or.inl rfl) (Or.inr hc) (Or.inr hd)
                exact hfr _ (hmem_gl a h1 (Or.inr ha)) _ (hmem_gl X h2 (Or.inl rfl)) _ (hmem_gl c h3 (Or.inr hc)) _ (hmem_gl d h4 (Or.inr hd)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
              · have ⟨h1, h2, h3, h4⟩ := hall_below a b c X hv (Or.inr (Or.inr (Or.inr rfl))) (Or.inr ha) (Or.inr hb) (Or.inr hc) (Or.inl rfl)
                exact hfr _ (hmem_gl a h1 (Or.inr ha)) _ (hmem_gl b h2 (Or.inr hb)) _ (hmem_gl c h3 (Or.inr hc)) _ (hmem_gl X h4 (Or.inl rfl)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
          -- Similarly for Ghigh (mirror of Glow)!
          have hhigh_sat : VHatSat Ghigh := by
            refine ⟨?_, ?_, ?_⟩
            · have hnd_f := nodup_filter_ok (fun X => decide (sub S X)) hG.1
              have hinj_f : ∀ x ∈ G.filter (fun X => decide (sub S X)),
                  ∀ y ∈ G.filter (fun X => decide (sub S X)), projHigh x = projHigh y → x = y := by
                intro x hx y hy heq
                have hxS := of_decide_eq_true (List.mem_filter.mp hx).2
                have hyS := of_decide_eq_true (List.mem_filter.mp hy).2
                rw [← hembed_proj_high x hxS, ← hembed_proj_high y hyS, heq]
              suffices h : ∀ l : List (SetN m), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, projHigh x = projHigh y → x = y) → (l.map projHigh).Nodup from
                h _ hnd_f hinj_f
              intro l hl hinj'; induction l with
              | nil => exact List.nodup_nil
              | cons a as ihl =>
                have ⟨han, has⟩ := List.nodup_cons.mp hl
                refine List.nodup_cons.mpr ⟨?_, ihl has (fun x hx y hy => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
                intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
                exact han (hinj' x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)
            · intro a ha b hb c hc d hd hv
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
              obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
              obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
              have haS := of_decide_eq_true (List.mem_filter.mp ha').2
              have hbS := of_decide_eq_true (List.mem_filter.mp hb').2
              have hcS := of_decide_eq_true (List.mem_filter.mp hc').2
              have hdS := of_decide_eq_true (List.mem_filter.mp hd').2
              have hne_iff : ∀ X Y, sub S X → sub S Y → (projHigh X ≠ projHigh Y ↔ X ≠ Y) := fun X Y hX hY =>
                ⟨fun h e => h (e ▸ rfl), fun h e => h (by rw [← hembed_proj_high X hX, ← hembed_proj_high Y hY, e])⟩
              exact hG.2.1 a' (List.mem_filter.mp ha').1 b' (List.mem_filter.mp hb').1
                c' (List.mem_filter.mp hc').1 d' (List.mem_filter.mp hd').1
                ⟨⟨⟨(hsub_high_iff _ _ haS hbS).mp hv.1.1.1, (hne_iff _ _ haS hbS).mp hv.1.1.2⟩,
                  ⟨(hsub_high_iff _ _ haS hcS).mp hv.1.2.1.1, (hne_iff _ _ haS hcS).mp hv.1.2.1.2⟩,
                  ⟨fun hs' => hv.1.2.2.1 ((hsub_high_iff _ _ hbS hcS).mpr hs'),
                   fun hs' => hv.1.2.2.2 ((hsub_high_iff _ _ hcS hbS).mpr hs')⟩⟩,
                 ⟨fun hs' => hv.2.1.1 ((hsub_high_iff _ _ hdS haS).mpr hs'),
                  fun hs' => hv.2.1.2 ((hsub_high_iff _ _ haS hdS).mpr hs')⟩,
                 ⟨fun hs' => hv.2.2.1.1 ((hsub_high_iff _ _ hdS hbS).mpr hs'),
                  fun hs' => hv.2.2.1.2 ((hsub_high_iff _ _ hbS hdS).mpr hs')⟩,
                 ⟨fun hs' => hv.2.2.2.1 ((hsub_high_iff _ _ hdS hcS).mpr hs'),
                  fun hs' => hv.2.2.2.2 ((hsub_high_iff _ _ hcS hdS).mpr hs')⟩⟩
            · intro B hB hfr
              let X := embedHigh B
              have hSX : sub S X := by
                intro j hj; simp only [X, embedHigh]
                by_cases hjm : j ∈ Sfalse
                · exfalso; have := (List.mem_filter.mp hjm).2; simp [hj] at this
                · simp [hjm]
              have hX_not : X ∉ G := fun hm =>
                hB (List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hm, decide_eq_true hSX⟩, hproj_embed_high B⟩)
              have hall_above : ∀ a b c d : SetN m, isVHat a b c d →
                  (a = X ∨ b = X ∨ c = X ∨ d = X) →
                  (a = X ∨ a ∈ G) → (b = X ∨ b ∈ G) → (c = X ∨ c ∈ G) → (d = X ∨ d ∈ G) →
                  sub S a ∧ sub S b ∧ sub S c ∧ sub S d := by
                intro a b c d hv hpos ha hb hc hd
                have hcompS : ∀ z, z = X ∨ z ∈ G → comp S z := fun z hz => by
                  cases hz with | inl e => exact Or.inl (e ▸ hSX) | inr hg => exact hScomp z hg
                have hnot_below : ∀ u v, u = X ∨ u ∈ G → v = X ∨ v ∈ G → inc u v → sub S u → sub S v :=
                  fun u v _ hv' huv hSu => by
                    cases hcompS v hv' with | inl hSv => exact hSv | inr hvS => exact False.elim (huv.2 (sub_trans hvS hSu))
                rcases hpos with rfl | rfl | rfl | rfl
                · have hdS := hnot_below X d (Or.inl rfl) hd (inc_symm hv.2.1) hSX
                  have hbS := hnot_below d b hd hb hv.2.2.1 hdS
                  have hcS := hnot_below d c hd hc hv.2.2.2 hdS
                  exact ⟨hSX, hbS, hcS, hdS⟩
                · have hdS := hnot_below X d (Or.inl rfl) hd (inc_symm hv.2.2.1) hSX
                  have haS := hnot_below d a hd ha hv.2.1 hdS
                  have hcS := hnot_below d c hd hc hv.2.2.2 hdS
                  exact ⟨haS, hSX, hcS, hdS⟩
                · have hdS := hnot_below X d (Or.inl rfl) hd (inc_symm hv.2.2.2) hSX
                  have haS := hnot_below d a hd ha hv.2.1 hdS
                  have hbS := hnot_below d b hd hb hv.2.2.1 hdS
                  exact ⟨haS, hbS, hSX, hdS⟩
                · have haS := hnot_below X a (Or.inl rfl) ha hv.2.1 hSX
                  have hbS := hnot_below X b (Or.inl rfl) hb hv.2.2.1 hSX
                  have hcS := hnot_below X c (Or.inl rfl) hc hv.2.2.2 hSX
                  exact ⟨haS, hbS, hcS, hSX⟩
              have hmem_gh : ∀ z, sub S z → (z = X ∨ z ∈ G) → projHigh z ∈ B :: Ghigh := fun z hzS hz => by
                cases hz with
                | inl e => subst e; exact List.mem_cons.mpr (Or.inl (hproj_embed_high B))
                | inr hg => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hg, decide_eq_true hzS⟩, rfl⟩)
              have hmap_hv : ∀ a b c d : SetN m, isVHat a b c d → sub S a → sub S b → sub S c → sub S d →
                  isVHat (projHigh a) (projHigh b) (projHigh c) (projHigh d) := by
                intro a b c d hv haS hbS hcS hdS
                have hne_iff : ∀ u v, sub S u → sub S v → u ≠ v → projHigh u ≠ projHigh v := fun u v hu hv' hne e =>
                  hne (by rw [← hembed_proj_high u hu, ← hembed_proj_high v hv', e])
                exact ⟨⟨⟨(hsub_high_iff _ _ haS hbS).mpr hv.1.1.1, hne_iff _ _ haS hbS hv.1.1.2⟩,
                        ⟨(hsub_high_iff _ _ haS hcS).mpr hv.1.2.1.1, hne_iff _ _ haS hcS hv.1.2.1.2⟩,
                        ⟨fun h => hv.1.2.2.1 ((hsub_high_iff _ _ hbS hcS).mp h), fun h => hv.1.2.2.2 ((hsub_high_iff _ _ hcS hbS).mp h)⟩⟩,
                       ⟨fun h => hv.2.1.1 ((hsub_high_iff _ _ hdS haS).mp h), fun h => hv.2.1.2 ((hsub_high_iff _ _ haS hdS).mp h)⟩,
                       ⟨fun h => hv.2.2.1.1 ((hsub_high_iff _ _ hdS hbS).mp h), fun h => hv.2.2.1.2 ((hsub_high_iff _ _ hbS hdS).mp h)⟩,
                       ⟨fun h => hv.2.2.2.1 ((hsub_high_iff _ _ hdS hcS).mp h), fun h => hv.2.2.2.2 ((hsub_high_iff _ _ hcS hdS).mp h)⟩⟩
              rcases vhat_of_add hG.2.1 hG.2.2 hX_not with ⟨b, hb, c, hc, d, hd, hv⟩ | ⟨a, ha, c, hc, d, hd, hv⟩ | ⟨a, ha, b, hb, c, hc, hv⟩
              · have ⟨h1, h2, h3, h4⟩ := hall_above X b c d hv (Or.inl rfl) (Or.inl rfl) (Or.inr hb) (Or.inr hc) (Or.inr hd)
                exact hfr _ (hmem_gh X h1 (Or.inl rfl)) _ (hmem_gh b h2 (Or.inr hb)) _ (hmem_gh c h3 (Or.inr hc)) _ (hmem_gh d h4 (Or.inr hd)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
              · have ⟨h1, h2, h3, h4⟩ := hall_above a X c d hv (Or.inr (Or.inl rfl)) (Or.inr ha) (Or.inl rfl) (Or.inr hc) (Or.inr hd)
                exact hfr _ (hmem_gh a h1 (Or.inr ha)) _ (hmem_gh X h2 (Or.inl rfl)) _ (hmem_gh c h3 (Or.inr hc)) _ (hmem_gh d h4 (Or.inr hd)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
              · have ⟨h1, h2, h3, h4⟩ := hall_above a b c X hv (Or.inr (Or.inr (Or.inr rfl))) (Or.inr ha) (Or.inr hb) (Or.inr hc) (Or.inl rfl)
                exact hfr _ (hmem_gh a h1 (Or.inr ha)) _ (hmem_gh b h2 (Or.inr hb)) _ (hmem_gh c h3 (Or.inr hc)) _ (hmem_gh X h4 (Or.inl rfl)) (hmap_hv _ _ _ _ hv h1 h2 h3 h4)
          have hsat1 : ∀ t (H : List (SetN t)), t = 1 → VHatSat H → 2 ≤ H.length :=
            fun t H ht hH => by subst ht; exact sat_VHat_n1 hH
          have hlow_high_ge : m + 3 ≤ Glow.length + Ghigh.length := by
            by_cases hs1 : s = 1
            · have h1 := hsat1 s Glow hs1 hlow_sat
              have h2 := ih (m - s) (by omega) (by omega) Ghigh hhigh_sat
              omega
            · have h1 := ih s (by omega) (by omega) Glow hlow_sat
              by_cases hs2 : m - s = 1
              · have h2 := hsat1 (m - s) Ghigh hs2 hhigh_sat
                omega
              · have h2 := ih (m - s) (by omega) (by omega) Ghigh hhigh_sat
                omega
          have hsum_G : Glow.length + Ghigh.length ≤ G.length + 1 := by
            dsimp only [Glow, Ghigh]
            rw [List.length_map, List.length_map]
            have hS_in_hi : S ∈ G.filter (fun X => decide (sub S X)) :=
              List.mem_filter.mpr ⟨hS_mem, decide_eq_true (sub_refl S)⟩
            have her := length_erase_pos hS_in_hi
            have hp : ∀ xs : List (SetN m),
                xs.countP (fun X => decide (sub X S)) + xs.countP (fun X => decide (ssub S X)) ≤ xs.length := by
              intro xs; induction xs with
              | nil => simp
              | cons a as iha =>
                simp only [List.countP_cons, List.length_cons]
                by_cases h1 : sub a S
                · have h2 : ¬ ssub S a := fun hs => hs.2 (sub_antisymm hs.1 h1)
                  simp [h1, h2]; omega
                · by_cases h2 : ssub S a
                  · simp [h1, h2]; omega
                  · simp [h1, h2]; omega
            have hle_er : ((G.filter (fun X => decide (sub S X))).erase S).length ≤
                (G.filter (fun X => decide (ssub S X))).length :=
              length_le_of_subset_nodup (nodup_erase_ok S (nodup_filter_ok _ hG.1)) (fun X hX => by
                have hne := ne_of_mem_erase_nd (nodup_filter_ok _ hG.1) hX
                have ⟨hXG, hXd⟩ := List.mem_filter.mp (List.mem_of_mem_erase hX)
                exact List.mem_filter.mpr ⟨hXG, decide_eq_true ⟨of_decide_eq_true hXd, hne.symm⟩⟩)
            have hpp := hp G
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hpp
            omega
          omega

theorem sat_VHat_exact {n : Nat} (hn : 2 ≤ n) :
    (∃ F : List (SetN n), VHatSat F ∧ F.length = n + 2) ∧
    (∀ F : List (SetN n), VHatSat F → n + 2 ≤ F.length) :=
  ⟨⟨upperFam n, upperFam_sat hn⟩, fun _ hsat => sat_VHat_ge_n_add_2 hn hsat⟩

end VHatExact

#print axioms VHatExact.isVHat_gives_embedding
#print axioms VHatExact.upperFam_sat
#print axioms VHatExact.sat_V_ge_n_add_1
#print axioms VHatExact.sat_VHat_ge_n_add_2
#print axioms VHatExact.sat_VHat_exact
