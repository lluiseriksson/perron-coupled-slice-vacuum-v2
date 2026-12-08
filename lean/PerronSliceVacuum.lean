import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# PerronSliceVacuum: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained Perron theory for strictly positive finite kernels over an ordered
field (existence-step subgraph improvement and compactness sum bound, Collatz-Wielandt
enclosures, direct uniqueness up to scale, real geometric and strict spectral dominance,
left-right biorthogonality and algebraic simplicity / Jordan-block exclusion, strict
monotonicity), similarity symmetrization and exact left-right duality for source-weighted
Z_2 lattice transfer kernels, Doob h-transform detailed balance, equivariant orbit
reduction, Dirichlet-form Rayleigh-Frobenius bounds, susceptibility-gap algebra, and
exact 4x4 (L=2) and 8x8 (L=3) coupled-ring rational witnesses.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-2YDE42KFDY8Y3AA0 (v2)
License: MIT
-/

namespace PerronSliceVacuum

open Lean.Grind

-- ============================================================================
-- SECTION 0A: PURE FIELD FINITE-SUM & MATRIX OPERATORS (NO ORDER ASSUMPTIONS)
-- ============================================================================

section FieldSums

theorem ite_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

variable {F : Type} [Field F]

/-- Canonical embedding of natural numbers into `F`. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

/-- Finite sum over `Fin n`. -/
def fsum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => fsum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Matrix-vector product `(A x)_i = ∑_j A i j * x j`. -/
def matVec {n : Nat} (A : Fin n → Fin n → F) (x : Fin n → F) (i : Fin n) : F :=
  fsum (fun j => A i j * x j)

/-- Dot product `∑_i x_i y_i`. -/
def dot {n : Nat} (x y : Fin n → F) : F :=
  fsum (fun i => x i * y i)

/-- Matrix transpose. -/
def transp {n : Nat} (A : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => A j i

/-- Matrix-matrix product. -/
def matMul {n : Nat} (A B : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i k => fsum (fun j => A i j * B j k)

/-- Source-weighted kernel `(K_w)(i, j) = w_i * K(i, j)`. -/
def sourceWeighted {n : Nat} (w : Fin n → F) (K : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => w i * K i j

theorem fsum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem fsum_zero {n : Nat} : fsum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fsum, ih]
    grind

theorem fsum_const {n : Nat} (c : F) : fsum (fun _ : Fin n => c) = nc n * c := by
  induction n with
  | zero => change (0 : F) = 0 * c; grind
  | succ m ih =>
    simp only [fsum, ih]
    change nc m * c + c = (nc m + 1) * c
    grind

theorem fsum_add {n : Nat} (f g : Fin n → F) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => change (0 : F) = 0 + 0; grind
  | succ m ih =>
    simp only [fsum, ih]
    grind

theorem fsum_sub {n : Nat} (f g : Fin n → F) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  induction n with
  | zero => change (0 : F) = 0 - 0; grind
  | succ m ih =>
    simp only [fsum, ih]
    grind

theorem fsum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    fsum (fun i => c * f i) = c * fsum f := by
  induction n with
  | zero => change (0 : F) = c * 0; grind
  | succ m ih =>
    simp only [fsum, ih]
    grind

theorem fsum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    fsum (fun i => f i * c) = fsum f * c := by
  induction n with
  | zero => change (0 : F) = 0 * c; grind
  | succ m ih =>
    simp only [fsum, ih]
    grind

theorem fsum_swap {n m : Nat} (f : Fin n → Fin m → F) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero
  | succ k ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← fsum_add]

theorem matVec_sub {n : Nat} (A : Fin n → Fin n → F) (x y : Fin n → F) (i : Fin n) :
    matVec A (fun j => x j - y j) i = matVec A x i - matVec A y i := by
  simp only [matVec]
  rw [← fsum_sub]
  apply fsum_congr; intro j; grind

theorem matVec_smul {n : Nat} (A : Fin n → Fin n → F) (c : F) (x : Fin n → F) (i : Fin n) :
    matVec A (fun j => c * x j) i = c * matVec A x i := by
  simp only [matVec]
  rw [← fsum_mul_left]
  apply fsum_congr; intro j; grind

theorem dot_matVec_eq_dot_transp {n : Nat} (A : Fin n → Fin n → F) (u v : Fin n → F) :
    dot u (matVec A v) = dot (matVec (transp A) u) v := by
  simp only [dot, matVec, transp]
  have h1 : fsum (fun i => u i * fsum (fun j => A i j * v j)) =
      fsum (fun i => fsum (fun j => u i * (A i j * v j))) := by
    apply fsum_congr; intro i; rw [← fsum_mul_left]
  have h2 : fsum (fun j => fsum (fun i => A i j * u i) * v j) =
      fsum (fun j => fsum (fun i => (A i j * u i) * v j)) := by
    apply fsum_congr; intro j; rw [← fsum_mul_right]
  rw [h1, h2, fsum_swap]
  apply fsum_congr; intro j
  apply fsum_congr; intro i
  grind

theorem fsum_kronecker {n : Nat} (i : Fin n) (f : Fin n → F) :
    fsum (fun j : Fin n => (if i = j then (1 : F) else 0) * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [fsum]
    by_cases hlast : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      have hz : ∀ j : Fin m, (if i = j.castSucc then (1 : F) else 0) * f j.castSucc = 0 := fun j => by
        have hne : i ≠ j.castSucc := by
          intro he; have := congrArg Fin.val he; simp [hlast] at this; omega
        rw [ite_f hne]; grind
      rw [fsum_congr hz, fsum_zero, hi, ite_t rfl]; grind
    · have hlt : i.val < m := by omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      have hlast0 : (if i = ⟨m, Nat.lt_succ_self m⟩ then (1 : F) else 0) * f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        have hne : i ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro he; have := congrArg Fin.val he; simp at this; omega
        rw [ite_f hne]; grind
      rw [hlast0]
      have hcongr : fsum (fun j : Fin m => (if i = j.castSucc then (1 : F) else 0) * f j.castSucc) =
          fsum (fun j : Fin m => (if i' = j then (1 : F) else 0) * f j.castSucc) := by
        apply fsum_congr; intro j
        rw [hi]
        by_cases he : i' = j
        · subst he; rw [ite_t rfl, ite_t rfl]
        · have hne : i'.castSucc ≠ j.castSucc := fun h => he (Fin.ext (by
            have hv := congrArg Fin.val h; simpa using hv))
          rw [ite_f hne, ite_f he]
      rw [hcongr, ih i' (fun j => f j.castSucc), hi]; grind

theorem fsum_reindex_bijection {n : Nat} (f g : Fin n → F)
    (π πInv : Fin n → Fin n)
    (hl : ∀ i, πInv (π i) = i) (hr : ∀ i, π (πInv i) = i)
    (heq : ∀ i, f (π i) = g i) : fsum f = fsum g := by
  have h1 : fsum (fun i => fsum (fun j => (if π i = j then (1 : F) else 0) * f j)) = fsum g := by
    have ha : ∀ i, fsum (fun j => (if π i = j then (1 : F) else 0) * f j) = g i := fun i => by
      rw [fsum_kronecker (π i) f, heq i]
    exact fsum_congr ha
  have h2 : fsum (fun j => fsum (fun i => (if π i = j then (1 : F) else 0) * f j)) = fsum f := by
    apply fsum_congr; intro j
    have hb : fsum (fun i => (if π i = j then (1 : F) else 0) * f j) =
        fsum (fun i => (if πInv j = i then (1 : F) else 0) * f j) := by
      apply fsum_congr; intro i
      by_cases h : π i = j
      · have h' : πInv j = i := by rw [← h, hl i]
        rw [ite_t h, ite_t h']
      · have h' : πInv j ≠ i := fun he => h (by rw [← he, hr j])
        rw [ite_f h, ite_f h']
    rw [hb]
    exact fsum_kronecker (πInv j) (fun _ => f j)
  rw [← h2, ← fsum_swap, h1]

theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

theorem forall_fin8 {P : Fin 8 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩)
    (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩) : ∀ i : Fin 8, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | n + 8 => omega

end FieldSums

-- ============================================================================
-- SECTION 0B: ORDERED-FIELD HELPERS
-- ============================================================================

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

omit [Field F] [Std.IsLinearOrder F] [OrderedRing F] in
theorem le_of_lt_f {a b : F} (h : a < b) : a ≤ b :=
  ((Std.LawfulOrderLT.lt_iff a b).mp h).1

theorem nc_nonneg (k : Nat) : (0 : F) ≤ nc k := by
  induction k with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    change (0 : F) ≤ nc k + 1
    grind

theorem ne_zero_of_pos {a : F} (ha : 0 < a) : a ≠ 0 := by
  intro h; rw [h] at ha; grind

omit [Std.LawfulOrderLT F] in
theorem mul_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

theorem mul_nonneg_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h : a * 0 ≤ a * b := OrderedRing.mul_le_mul_of_nonneg_left hb ha
  grind

theorem sq_nonneg_val (a : F) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact mul_nonneg_of_nonneg h h
  · have hna : 0 ≤ -a := by grind
    have hmul := mul_nonneg_of_nonneg hna hna
    have heq : (-a) * (-a) = a * a := by grind
    rw [← heq]; exact hmul

theorem inv_pos_of_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := OrderedRing.mul_le_mul_of_nonneg_left hle (le_of_lt_f ha)
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos ha)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

theorem div_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem mul_inv_self_pos {a : F} (ha : 0 < a) : a * a⁻¹ = 1 :=
  Field.mul_inv_cancel (ne_zero_of_pos ha)

theorem div_mul_cancel_pos {a b : F} (hb : 0 < b) : (a / b) * b = a := by
  rw [Field.div_eq_mul_inv]
  have h := mul_inv_self_pos hb
  grind

theorem mul_div_cancel_pos {a b : F} (hb : 0 < b) : (a * b) / b = a := by
  rw [Field.div_eq_mul_inv]
  have h := mul_inv_self_pos hb
  grind

theorem div_le_div_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  exact OrderedRing.mul_le_mul_of_nonneg_right hab (le_of_lt_f (inv_pos_of_pos hc))

theorem div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have hdiff : 0 < (b - a) * c⁻¹ := mul_pos_of_pos (by grind) (inv_pos_of_pos hc)
  grind

theorem fsum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ m ih =>
    simp only [fsum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    grind

theorem fsum_le_fsum {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  have hd : ∀ i, 0 ≤ g i - f i := fun i => by have := h i; grind
  have hsum := fsum_nonneg hd
  rw [fsum_sub] at hsum
  grind

theorem fsum_pos_of_nonneg_ex_pos {n : Nat} {f : Fin n → F}
    (hge : ∀ i, 0 ≤ f i) (hex : ∃ i, 0 < f i) : 0 < fsum f := by
  induction n with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    simp only [fsum]
    rcases hex with ⟨i, hi⟩
    by_cases hlast : i.val = m
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      rw [heq] at hi
      have h1 := fsum_nonneg (fun j : Fin m => hge j.castSucc)
      grind
    · have hlt : i.val < m := by omega
      have h1 := ih (fun j => hge j.castSucc) ⟨⟨i.val, hlt⟩, hi⟩
      have h2 := hge ⟨m, Nat.lt_succ_self m⟩
      grind

theorem fsum_lt_fsum {n : Nat} {f g : Fin n → F}
    (hle : ∀ i, f i ≤ g i) (hex : ∃ i, f i < g i) : fsum f < fsum g := by
  have hge : ∀ i, 0 ≤ g i - f i := fun i => by have := hle i; grind
  rcases hex with ⟨i, hi⟩
  have hpos : 0 < fsum (fun j => g j - f j) :=
    fsum_pos_of_nonneg_ex_pos hge ⟨i, by grind⟩
  rw [fsum_sub] at hpos
  grind

theorem exists_min_fin {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i0 ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun i => ?_⟩
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hi]; exact Std.IsPreorder.le_refl _
    | succ k =>
      rcases ih (Nat.zero_lt_succ k) (fun j => f j.castSucc) with ⟨i0, hi0⟩
      let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self _⟩
      by_cases h : f i0.castSucc ≤ f last
      · refine ⟨i0.castSucc, fun i => ?_⟩
        by_cases hl : i.val = k + 1
        · have heq : i = last := Fin.ext hl
          rw [heq]; exact h
        · exact hi0 ⟨i.val, by omega⟩
      · refine ⟨last, fun i => ?_⟩
        by_cases hl : i.val = k + 1
        · have heq : i = last := Fin.ext hl
          rw [heq]; exact Std.IsPreorder.le_refl _
        · have h1 := hi0 ⟨i.val, by omega⟩
          have h2 : f last ≤ f i0.castSucc := by grind
          exact Std.IsPreorder.le_trans _ _ _ h2 h1

theorem exists_max_fin {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    ∃ i1 : Fin n, ∀ i : Fin n, f i ≤ f i1 := by
  rcases exists_min_fin hn (fun i => -f i) with ⟨i1, hi1⟩
  refine ⟨i1, fun i => ?_⟩
  have h := hi1 i
  grind

-- ============================================================================
-- SECTION 1: POSITIVITY, COMPACTNESS STEP, AND COLLATZ-WIELANDT CORE
-- ============================================================================

/-- Theorem 1 (Lemma 2.1): Strictly positive kernel maps nonzero nonnegative vectors
to entrywise strictly positive vectors. -/
theorem matVec_pos_of_nonneg_ne_zero {n : Nat} {A : Fin n → Fin n → F} {x : Fin n → F}
    (hA : ∀ i j, 0 < A i j) (hx : ∀ j, 0 ≤ x j) (hne : ∃ j0, x j0 ≠ 0) :
    ∀ i, 0 < matVec A x i := by
  intro i
  rcases hne with ⟨j0, hj0⟩
  have hj0_pos : 0 < x j0 := by have := hx j0; grind
  apply fsum_pos_of_nonneg_ex_pos
  · intro j; exact mul_nonneg_of_nonneg (le_of_lt_f (hA i j)) (hx j)
  · exact ⟨j0, mul_pos_of_pos (hA i j0) hj0_pos⟩

/-- Theorem 2 (Lemma 2.2): A nonnegative eigenvector of a strictly positive kernel
with a vanishing entry is identically zero. -/
theorem nonneg_eigenvec_zero_entry_eq_zero {n : Nat} {A : Fin n → Fin n → F}
    {z : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hz : ∀ j, 0 ≤ z j)
    (heig : ∀ i, matVec A z i = lam * z i) (hzero : ∃ i0, z i0 = 0) :
    ∀ j, z j = 0 := by
  intro j
  apply Classical.byContradiction
  intro hj
  have hpos := matVec_pos_of_nonneg_ne_zero hA hz ⟨j, hj⟩
  rcases hzero with ⟨i0, hi0⟩
  have h1 := hpos i0
  rw [heig i0, hi0] at h1
  grind

/-- Theorem 3 (Lemma 2.3): Any entrywise strictly positive eigenvector of a strictly
positive kernel on a nonempty index type has strictly positive eigenvalue. -/
theorem eigenvalue_pos_of_pos_eigenvec {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (heig : ∀ i, matVec A v i = lam * v i) : 0 < lam := by
  let i0 : Fin n := ⟨0, hn⟩
  have hpos := matVec_pos_of_nonneg_ne_zero hA (fun j => le_of_lt_f (hv j))
    ⟨i0, ne_zero_of_pos (hv i0)⟩ i0
  rw [heig i0] at hpos
  apply Classical.byContradiction
  intro hnot
  have hle : lam ≤ 0 := by grind
  have hmul : lam * v i0 ≤ 0 * v i0 := OrderedRing.mul_le_mul_of_nonneg_right hle (le_of_lt_f (hv i0))
  grind

/-- Theorem 4 (Lemma 4.2): Summing the subgraph constraint `r x ≤ A x` over the simplex
gives the explicit compactness upper bound `r ≤ n * M` without any thickened simplex. -/
theorem simplex_constraint_sum_bound {n : Nat} {A : Fin n → Fin n → F}
    {x : Fin n → F} {r M : F}
    (hM : ∀ i j, A i j ≤ M) (hx : ∀ j, 0 ≤ x j) (hsum1 : fsum x = 1)
    (hsub : ∀ i, r * x i ≤ matVec A x i) : r ≤ nc n * M := by
  have h1 : fsum (fun i => r * x i) ≤ fsum (fun i => matVec A x i) := fsum_le_fsum hsub
  rw [fsum_mul_left, hsum1] at h1
  have hrow : ∀ i, matVec A x i ≤ M := by
    intro i
    simp only [matVec]
    have hle : fsum (fun j => A i j * x j) ≤ fsum (fun j => M * x j) :=
      fsum_le_fsum (fun j => OrderedRing.mul_le_mul_of_nonneg_right (hM i j) (hx j))
    rw [fsum_mul_left, hsum1] at hle
    grind
  have h2 : fsum (fun i => matVec A x i) ≤ fsum (fun _ : Fin n => M) := fsum_le_fsum hrow
  rw [fsum_const] at h2
  grind

/-- Theorem 5 (Core Improvement Step of Existence): If `x ∈ Δ_n` satisfies `r x ≤ A x`
with strict inequality at some coordinate `i0`, then normalizing `y = Ax / ∑(Ax)` yields
an entrywise strictly positive `y ∈ Δ_n` and `ε > 0` with `(r + ε) y ≤ A y`. -/
theorem non_eigenvec_strict_improvement {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {x : Fin n → F} {r : F}
    (hA : ∀ i j, 0 < A i j) (hx : ∀ j, 0 ≤ x j) (hsum1 : fsum x = 1)
    (hsub : ∀ i, r * x i ≤ matVec A x i) (hstrict : ∃ i0, r * x i0 < matVec A x i0) :
    ∃ (y : Fin n → F) (eps : F),
      (∀ i, 0 < y i) ∧ fsum y = 1 ∧ 0 < eps ∧ ∀ i, (r + eps) * y i ≤ matVec A y i := by
  let z : Fin n → F := fun j => matVec A x j - r * x j
  have hz_ge : ∀ j, 0 ≤ z j := fun j => by have := hsub j; grind
  rcases hstrict with ⟨i0, hi0⟩
  have hAz_pos : ∀ i, 0 < matVec A z i :=
    matVec_pos_of_nonneg_ne_zero hA hz_ge ⟨i0, by grind⟩
  have hx_ne : ∃ j0, x j0 ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hz0 : ∀ j, x j = 0 := fun j =>
      Classical.byContradiction fun hne => hall ⟨j, hne⟩
    have h0 : fsum x = 0 := by rw [fsum_congr hz0]; exact fsum_zero
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  have hAx_pos : ∀ i, 0 < matVec A x i := matVec_pos_of_nonneg_ne_zero hA hx hx_ne
  let S : F := fsum (matVec A x)
  have hS_pos : 0 < S :=
    fsum_pos_of_nonneg_ex_pos (fun i => le_of_lt_f (hAx_pos i)) ⟨⟨0, hn⟩, hAx_pos ⟨0, hn⟩⟩
  let y : Fin n → F := fun i => matVec A x i / S
  have hy_pos : ∀ i, 0 < y i := fun i => div_pos_of_pos (hAx_pos i) hS_pos
  have hy_sum : fsum y = 1 := by
    have h1 : fsum y = fsum (fun i => matVec A x i * S⁻¹) :=
      fsum_congr (fun i => Field.div_eq_mul_inv _ _)
    rw [h1, fsum_mul_right]
    exact mul_inv_self_pos hS_pos
  have hgap : ∀ i, 0 < (matVec A y i - r * y i) / y i := by
    intro i
    have hAy : matVec A y i = matVec A (matVec A x) i / S := by
      have h1 : y = fun j => S⁻¹ * matVec A x j := by
        funext j; dsimp only [y]; rw [Field.div_eq_mul_inv]; grind
      rw [h1, matVec_smul, Field.div_eq_mul_inv]; grind
    have hAAx_gt : r * matVec A x i < matVec A (matVec A x) i := by
      have h1 := hAz_pos i
      have h2 : matVec A z i = matVec A (matVec A x) i - r * matVec A x i := by
        change matVec A (fun j => matVec A x j - r * x j) i = _
        rw [matVec_sub, matVec_smul]
      rw [h2] at h1; grind
    have hnum : 0 < matVec A y i - r * y i := by
      rw [hAy]
      have hdiv := div_lt_div_of_pos_right hAAx_gt hS_pos
      have hry : r * y i = (r * matVec A x i) / S := by
        change r * (matVec A x i / S) = _
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      rw [hry]; grind
    exact div_pos_of_pos hnum (hy_pos i)
  rcases exists_min_fin hn (fun i => (matVec A y i - r * y i) / y i) with ⟨imin, himin⟩
  let eps : F := (matVec A y imin - r * y imin) / y imin
  refine ⟨y, eps, hy_pos, hy_sum, hgap imin, fun i => ?_⟩
  have hle : eps ≤ (matVec A y i - r * y i) / y i := himin i
  have hmul := OrderedRing.mul_le_mul_of_nonneg_right hle (le_of_lt_f (hy_pos i))
  rw [div_mul_cancel_pos (hy_pos i)] at hmul
  grind

/-- Theorem 6 (A Posteriori Positivity, Remark 4.4): Any simplex maximizer satisfying
`A v = λ v` automatically satisfies `0 < λ` and `∀ i, 0 < v i`. -/
theorem a_posteriori_positivity {n : Nat} {A : Fin n → Fin n → F}
    {v : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 ≤ v i) (hsum1 : fsum v = 1)
    (heig : ∀ i, matVec A v i = lam * v i) : 0 < lam ∧ ∀ i, 0 < v i := by
  have hv_ne : ∃ j0, v j0 ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hz0 : ∀ j, v j = 0 := fun j => Classical.byContradiction fun hne => hall ⟨j, hne⟩
    have h0 : fsum v = 0 := by rw [fsum_congr hz0]; exact fsum_zero
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  have hAv_pos : ∀ i, 0 < matVec A v i := matVec_pos_of_nonneg_ne_zero hA hv hv_ne
  rcases hv_ne with ⟨j0, hj0⟩
  have hj0_pos : 0 < v j0 := by have := hv j0; grind
  have hlam : 0 < lam := by
    have h1 := hAv_pos j0
    rw [heig j0] at h1
    apply Classical.byContradiction
    intro hnot
    have hle : lam ≤ 0 := by grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right hle (le_of_lt_f hj0_pos)
    grind
  refine ⟨hlam, fun i => ?_⟩
  have h1 := hAv_pos i
  rw [heig i] at h1
  apply Classical.byContradiction
  intro hnot
  have hle : v i ≤ 0 := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (le_of_lt_f hlam)
  grind

-- ============================================================================
-- SECTION 2: COLLATZ-WIELANDT, UNIQUENESS, SIMPLICITY, SPECTRAL DOMINANCE
-- ============================================================================

/-- Theorem 7 (Collatz-Wielandt Enclosure): For any `x ≫ 0`, if `m x ≤ A x ≤ M x`,
then `m ≤ λ ≤ M`. -/
theorem collatz_wielandt_enclosure {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v x : Fin n → F} {lam m M : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ i, matVec A v i = lam * v i)
    (hlo : ∀ i, m * x i ≤ matVec A x i) (hhi : ∀ i, matVec A x i ≤ M * x i) :
    m ≤ lam ∧ lam ≤ M := by
  constructor
  · rcases exists_max_fin hn (fun i => x i / v i) with ⟨i1, hi1⟩
    let C : F := x i1 / v i1
    have hle : ∀ j, x j ≤ C * v j := fun j => by
      have h := OrderedRing.mul_le_mul_of_nonneg_right (hi1 j) (le_of_lt_f (hv j))
      rw [div_mul_cancel_pos (hv j)] at h; exact h
    have hAx_le : matVec A x i1 ≤ C * matVec A v i1 := by
      rw [← matVec_smul]
      exact fsum_le_fsum (fun j => OrderedRing.mul_le_mul_of_nonneg_left (hle j) (le_of_lt_f (hA i1 j)))
    have hxi1 : C * v i1 = x i1 := div_mul_cancel_pos (hv i1)
    have h1 := hlo i1
    rw [heig i1] at hAx_le
    have h2 : m * x i1 ≤ lam * x i1 := by
      have h3 : C * (lam * v i1) = lam * (C * v i1) := by grind
      rw [h3, hxi1] at hAx_le; grind
    apply Classical.byContradiction
    intro hnot
    have hmul : 0 < (m - lam) * x i1 := mul_pos_of_pos (by grind) (hx i1)
    grind
  · rcases exists_min_fin hn (fun i => x i / v i) with ⟨i0, hi0⟩
    let c : F := x i0 / v i0
    have hge : ∀ j, c * v j ≤ x j := fun j => by
      have h := OrderedRing.mul_le_mul_of_nonneg_right (hi0 j) (le_of_lt_f (hv j))
      rw [div_mul_cancel_pos (hv j)] at h; exact h
    have hAx_ge : c * matVec A v i0 ≤ matVec A x i0 := by
      rw [← matVec_smul]
      exact fsum_le_fsum (fun j => OrderedRing.mul_le_mul_of_nonneg_left (hge j) (le_of_lt_f (hA i0 j)))
    have hxi0 : c * v i0 = x i0 := div_mul_cancel_pos (hv i0)
    have h1 := hhi i0
    rw [heig i0] at hAx_ge
    have h2 : lam * x i0 ≤ M * x i0 := by
      have h3 : c * (lam * v i0) = lam * (c * v i0) := by grind
      rw [h3, hxi0] at hAx_ge; grind
    apply Classical.byContradiction
    intro hnot
    have hmul : 0 < (lam - M) * x i0 := mul_pos_of_pos (by grind) (hx i0)
    grind

/-- Theorem 8 (Strict Collatz-Wielandt Lower Bound): If `m x ≤ A x` with strict inequality
at some coordinate, then `m < λ` strictly. -/
theorem collatz_wielandt_lower_strict {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v x : Fin n → F} {lam m : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ i, matVec A v i = lam * v i)
    (hlo : ∀ i, m * x i ≤ matVec A x i) (hstrict : ∃ i0, m * x i0 < matVec A x i0) :
    m < lam := by
  rcases exists_max_fin hn (fun i => x i / v i) with ⟨i1, hi1⟩
  let C : F := x i1 / v i1
  have hle : ∀ j, x j ≤ C * v j := fun j => by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hi1 j) (le_of_lt_f (hv j))
    rw [div_mul_cancel_pos (hv j)] at h; exact h
  have hxi1 : C * v i1 = x i1 := div_mul_cancel_pos (hv i1)
  by_cases heq_all : ∀ j, x j = C * v j
  · rcases hstrict with ⟨i0, hi0⟩
    have hAx0 : matVec A x i0 = lam * x i0 := by
      have h1 : matVec A x i0 = matVec A (fun j => C * v j) i0 := by
        simp only [matVec]; apply fsum_congr; intro j; rw [heq_all j]
      rw [h1, matVec_smul, heig i0, heq_all i0]; grind
    rw [hAx0] at hi0
    apply Classical.byContradiction
    intro hnot
    have hmul : 0 ≤ (m - lam) * x i0 := mul_nonneg_of_nonneg (by grind) (le_of_lt_f (hx i0))
    grind
  · have hex_lt : ∃ j0, x j0 < C * v j0 := by
      apply Classical.byContradiction
      intro hno
      apply heq_all; intro j
      have h1 := hle j
      have h2 : ¬ (x j < C * v j) := fun hlt => hno ⟨j, hlt⟩
      grind
    rcases hex_lt with ⟨j0, hj0⟩
    have hAx_lt : matVec A x i1 < C * matVec A v i1 := by
      rw [← matVec_smul]
      apply fsum_lt_fsum
      · intro j; exact OrderedRing.mul_le_mul_of_nonneg_left (hle j) (le_of_lt_f (hA i1 j))
      · exact ⟨j0, by
          have hpos := mul_pos_of_pos (hA i1 j0) (by grind : 0 < C * v j0 - x j0)
          grind⟩
    rw [heig i1] at hAx_lt
    have h3 : C * (lam * v i1) = lam * (C * v i1) := by grind
    rw [h3, hxi1] at hAx_lt
    have h1 := hlo i1
    apply Classical.byContradiction
    intro hnot
    have hmul : 0 ≤ (m - lam) * x i1 := mul_nonneg_of_nonneg (by grind) (le_of_lt_f (hx i1))
    grind

/-- Theorem 9 (Real Geometric Simplicity, Theorem 3.1): Every vector satisfying
`A w = λ w` is a scalar multiple of the strictly positive Perron eigenvector `v`. -/
theorem perron_real_geometric_simplicity {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v w : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (hv_eig : ∀ i, matVec A v i = lam * v i)
    (hw_eig : ∀ i, matVec A w i = lam * w i) :
    ∃ c : F, ∀ i, w i = c * v i := by
  rcases exists_min_fin hn (fun i => w i / v i) with ⟨i0, hi0⟩
  let c : F := w i0 / v i0
  let z : Fin n → F := fun i => w i - c * v i
  have hz_ge : ∀ i, 0 ≤ z i := fun i => by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hi0 i) (le_of_lt_f (hv i))
    rw [div_mul_cancel_pos (hv i)] at h; grind
  have hz_zero : z i0 = 0 := by
    change w i0 - (w i0 / v i0) * v i0 = 0
    rw [div_mul_cancel_pos (hv i0)]; grind
  have hz_eig : ∀ i, matVec A z i = lam * z i := fun i => by
    change matVec A (fun j => w j - c * v j) i = lam * (w i - c * v i)
    rw [matVec_sub, matVec_smul, hw_eig i, hv_eig i]; grind
  have hz_all := nonneg_eigenvec_zero_entry_eq_zero hA hz_ge hz_eig ⟨i0, hz_zero⟩
  refine ⟨c, fun i => ?_⟩
  have h := hz_all i
  change w i - c * v i = 0 at h
  grind

/-- Theorem 10 (Self-Contained Uniqueness Up to Scale, discharging v1's external [2] import):
Any two entrywise strictly positive eigenvectors share the same eigenvalue and are
positive scalar multiples of one another. -/
theorem perron_uniqueness_up_to_scale {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v w : Fin n → F} {lam mu : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hv_eig : ∀ i, matVec A v i = lam * v i)
    (hw_eig : ∀ i, matVec A w i = mu * w i) :
    lam = mu ∧ ∃ c : F, 0 < c ∧ ∀ i, w i = c * v i := by
  have hcw := collatz_wielandt_enclosure hn hA hv hw hv_eig
    (fun i => by rw [hw_eig i]; exact Std.IsPreorder.le_refl _)
    (fun i => by rw [hw_eig i]; exact Std.IsPreorder.le_refl _)
  have hlm : lam = mu := by grind
  rw [← hlm] at hw_eig
  rcases perron_real_geometric_simplicity hn hA hv hv_eig hw_eig with ⟨c, hc⟩
  have hc_pos : 0 < c := by
    let i0 : Fin n := ⟨0, hn⟩
    have h1 := hw i0
    rw [hc i0] at h1
    apply Classical.byContradiction
    intro hnot
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right (by grind : c ≤ 0) (le_of_lt_f (hv i0))
    grind
  exact ⟨hlm, c, hc_pos, hc⟩

/-- Absolute value in an ordered field. -/
noncomputable def absF (a : F) : F :=
  letI := Classical.propDecidable
  if 0 ≤ a then a else -a

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem absF_of_nonneg {a : F} (h : 0 ≤ a) : absF a = a := by
  unfold absF; exact @ite_t _ _ (Classical.propDecidable _) _ _ h

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem absF_of_not_nonneg {a : F} (h : ¬ (0 ≤ a)) : absF a = -a := by
  unfold absF; exact @ite_f _ _ (Classical.propDecidable _) _ _ h

theorem absF_nonneg (a : F) : 0 ≤ absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; exact h
  · rw [absF_of_not_nonneg h]; grind

theorem absF_pos_of_ne_zero {a : F} (ha : a ≠ 0) : 0 < absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; grind
  · rw [absF_of_not_nonneg h]; grind

theorem le_absF (a : F) : a ≤ absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; exact Std.IsPreorder.le_refl a
  · rw [absF_of_not_nonneg h]; grind

theorem neg_le_absF (a : F) : -a ≤ absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; grind
  · rw [absF_of_not_nonneg h]; exact Std.IsPreorder.le_refl (-a)

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg_of_nonneg ha hb
    rw [absF_of_nonneg ha, absF_of_nonneg hb, absF_of_nonneg hab]
  · have hnb : 0 ≤ -b := by grind
    have hab : a * b ≤ 0 := by have h := mul_nonneg_of_nonneg ha hnb; grind
    rw [absF_of_nonneg ha, absF_of_not_nonneg hb]
    by_cases hab0 : 0 ≤ a * b
    · rw [absF_of_nonneg hab0]; grind
    · rw [absF_of_not_nonneg hab0]; grind
  · have hna : 0 ≤ -a := by grind
    have hab : a * b ≤ 0 := by have h := mul_nonneg_of_nonneg hna hb; grind
    rw [absF_of_not_nonneg ha, absF_of_nonneg hb]
    by_cases hab0 : 0 ≤ a * b
    · rw [absF_of_nonneg hab0]; grind
    · rw [absF_of_not_nonneg hab0]; grind
  · have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have hab : 0 ≤ a * b := by have h := mul_nonneg_of_nonneg hna hnb; grind
    rw [absF_of_not_nonneg ha, absF_of_not_nonneg hb, absF_of_nonneg hab]; grind

theorem absF_fsum_le {n : Nat} (f : Fin n → F) :
    absF (fsum f) ≤ fsum (fun i => absF (f i)) := by
  have h1 : fsum f ≤ fsum (fun i => absF (f i)) := fsum_le_fsum (fun i => le_absF (f i))
  have h2 : -fsum f ≤ fsum (fun i => absF (f i)) := by
    have hneg : -fsum f = fsum (fun i => -f i) := by
      have h := fsum_mul_left (-1 : F) f
      have h0 : fsum (fun i => (-1 : F) * f i) = fsum (fun i => -f i) :=
        fsum_congr (fun i => by grind)
      rw [h0] at h; grind
    rw [hneg]
    exact fsum_le_fsum (fun i => neg_le_absF (f i))
  by_cases h : 0 ≤ fsum f
  · rw [absF_of_nonneg h]; exact h1
  · rw [absF_of_not_nonneg h]; exact h2

/-- Theorem 11 (Strict Real Spectral Dominance): Every real eigenvalue `η ≠ λ` of a
strictly positive kernel satisfies `|η| < λ` strictly (no `-λ` eigenvalue either!). -/
theorem perron_real_strict_dominance {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v z : Fin n → F} {lam eta : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (hv_eig : ∀ i, matVec A v i = lam * v i)
    (hz_ne : ∃ j0, z j0 ≠ 0) (hz_eig : ∀ i, matVec A z i = eta * z i)
    (hne : eta ≠ lam) : absF eta < lam := by
  let u : Fin n → F := fun i => absF (z i)
  rcases exists_max_fin hn (fun i => u i / v i) with ⟨i1, hi1⟩
  let M : F := u i1 / v i1
  have hM_pos : 0 < M := by
    rcases hz_ne with ⟨j0, hj0⟩
    have h0 : 0 < u j0 / v j0 := div_pos_of_pos (absF_pos_of_ne_zero hj0) (hv j0)
    have h1 := hi1 j0; grind
  have hle : ∀ j, u j ≤ M * v j := fun j => by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hi1 j) (le_of_lt_f (hv j))
    rw [div_mul_cancel_pos (hv j)] at h; exact h
  have hui1 : M * v i1 = u i1 := div_mul_cancel_pos (hv i1)
  have htri : ∀ i, absF eta * u i ≤ matVec A u i := fun i => by
    have h1 : absF eta * u i = absF (matVec A z i) := by
      rw [hz_eig i, absF_mul]
    rw [h1]
    have h2 := absF_fsum_le (fun j => A i j * z j)
    have h3 : fsum (fun j => absF (A i j * z j)) = matVec A u i := by
      apply fsum_congr; intro j
      rw [absF_mul, absF_of_nonneg (le_of_lt_f (hA i j))]
    rw [← h3]; exact h2
  have hAu_le : matVec A u i1 ≤ M * matVec A v i1 := by
    rw [← matVec_smul]
    exact fsum_le_fsum (fun j => OrderedRing.mul_le_mul_of_nonneg_left (hle j) (le_of_lt_f (hA i1 j)))
  rw [hv_eig i1] at hAu_le
  have hM_eq : M * (lam * v i1) = lam * u i1 := by rw [← hui1]; grind
  rw [hM_eq] at hAu_le
  have hle_lam : absF eta ≤ lam := by
    have h1 := htri i1
    have hu1_pos : 0 < u i1 := by rw [← hui1]; exact mul_pos_of_pos hM_pos (hv i1)
    apply Classical.byContradiction
    intro hnot
    have hmul : 0 < (absF eta - lam) * u i1 := mul_pos_of_pos (by grind) hu1_pos
    grind
  apply Classical.byContradiction
  intro hnot
  have heq : absF eta = lam := by grind
  have hu_eq : ∀ j, u j = M * v j := by
    intro j
    apply Classical.byContradiction
    intro hjne
    have hlt : u j < M * v j := by have := hle j; grind
    have hstrict : matVec A u i1 < M * matVec A v i1 := by
      rw [← matVec_smul]
      apply fsum_lt_fsum
      · intro k; exact OrderedRing.mul_le_mul_of_nonneg_left (hle k) (le_of_lt_f (hA i1 k))
      · exact ⟨j, by have := mul_pos_of_pos (hA i1 j) (by grind : 0 < M * v j - u j); grind⟩
    rw [hv_eig i1, hM_eq] at hstrict
    have h1 := htri i1
    rw [heq] at h1; grind
  have hsign_same : (∀ j, z j = u j) ∨ (∀ j, z j = -u j) := by
    have hsum_eq : absF (matVec A z i1) = matVec A u i1 := by
      have h1 : absF (matVec A z i1) = lam * u i1 := by rw [hz_eig i1, absF_mul, heq]
      have h2 : matVec A u i1 = lam * u i1 := by
        have h3 : matVec A u i1 = matVec A (fun j => M * v j) i1 := by
          simp only [matVec]; apply fsum_congr; intro j; rw [hu_eq j]
        rw [h3, matVec_smul, hv_eig i1, hM_eq]
      rw [h1, h2]
    by_cases hpos_sum : 0 ≤ matVec A z i1
    · left
      have hsum_pos : matVec A z i1 = matVec A u i1 := by
        rw [← absF_of_nonneg hpos_sum, hsum_eq]
      intro j
      apply Classical.byContradiction
      intro hjne
      have hlt : z j < u j := by have := le_absF (z j); grind
      have hstrict : matVec A z i1 < matVec A u i1 := by
        apply fsum_lt_fsum
        · intro k; exact OrderedRing.mul_le_mul_of_nonneg_left (le_absF (z k)) (le_of_lt_f (hA i1 k))
        · exact ⟨j, by have := mul_pos_of_pos (hA i1 j) (by grind : 0 < u j - z j); grind⟩
      grind
    · right
      have hsum_neg : -matVec A z i1 = matVec A u i1 := by
        rw [← absF_of_not_nonneg hpos_sum, hsum_eq]
      intro j
      apply Classical.byContradiction
      intro hjne
      have hlt : -z j < u j := by have := neg_le_absF (z j); grind
      have hstrict : -matVec A z i1 < matVec A u i1 := by
        have hneg : -matVec A z i1 = fsum (fun k => A i1 k * (-z k)) := by
          simp only [matVec]
          have h := fsum_mul_left (-1 : F) (fun k => A i1 k * z k)
          have h0 : fsum (fun k => (-1 : F) * (A i1 k * z k)) = fsum (fun k => A i1 k * (-z k)) :=
            fsum_congr (fun k => by grind)
          rw [h0] at h; grind
        rw [hneg]
        apply fsum_lt_fsum
        · intro k; exact OrderedRing.mul_le_mul_of_nonneg_left (neg_le_absF (z k)) (le_of_lt_f (hA i1 k))
        · exact ⟨j, by have := mul_pos_of_pos (hA i1 j) (by grind : 0 < u j - (-z j)); grind⟩
      grind
  have hlam_eq_eta : eta = lam := by
    rcases hsign_same with hplus | hminus
    · have hz_eq : ∀ j, z j = M * v j := fun j => by rw [hplus j, hu_eq j]
      have h1 : matVec A z i1 = lam * (M * v i1) := by
        have h2 : matVec A z i1 = matVec A (fun j => M * v j) i1 := by
          simp only [matVec]; apply fsum_congr; intro j; rw [hz_eq j]
        rw [h2, matVec_smul, hv_eig i1]; grind
      rw [hz_eig i1, hz_eq i1] at h1
      have hpos := mul_pos_of_pos hM_pos (hv i1)
      have := mul_inv_self_pos hpos
      grind
    · have hz_eq : ∀ j, z j = (-M) * v j := fun j => by rw [hminus j, hu_eq j]; grind
      have h1 : matVec A z i1 = lam * ((-M) * v i1) := by
        have h2 : matVec A z i1 = matVec A (fun j => (-M) * v j) i1 := by
          simp only [matVec]; apply fsum_congr; intro j; rw [hz_eq j]
        rw [h2, matVec_smul, hv_eig i1]; grind
      rw [hz_eig i1, hz_eq i1] at h1
      have hpos := mul_pos_of_pos hM_pos (hv i1)
      have := mul_inv_self_pos hpos
      grind
  exact hne hlam_eq_eta

/-- Theorem 12 (Left-Right Perron Pairing): Entrywise strictly positive left and right
eigenvectors of `A` have strictly positive inner product and identical eigenvalue. -/
theorem left_right_eigenvalue_eq {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {u v : Fin n → F} {lam mu : F}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu_eig : ∀ j, matVec (transp A) u j = mu * u j)
    (hv_eig : ∀ i, matVec A v i = lam * v i) :
    0 < dot u v ∧ lam = mu := by
  have hdot : 0 < dot u v :=
    fsum_pos_of_nonneg_ex_pos
      (fun i => mul_nonneg_of_nonneg (le_of_lt_f (hu i)) (le_of_lt_f (hv i)))
      ⟨⟨0, hn⟩, mul_pos_of_pos (hu ⟨0, hn⟩) (hv ⟨0, hn⟩)⟩
  have h1 : dot u (matVec A v) = lam * dot u v := by
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i; rw [hv_eig i]; grind
  have h2 : dot (matVec (transp A) u) v = mu * dot u v := by
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i; rw [hu_eig i]; grind
  have heq : lam * dot u v = mu * dot u v := by
    rw [← h1, ← h2]; exact dot_matVec_eq_dot_transp A u v
  have hinv := mul_inv_self_pos hdot
  exact ⟨hdot, by grind⟩

/-- Theorem 13 (Algebraic Simplicity / Jordan-Block Exclusion): If `(A - λI)^2 w = 0`,
then `(A - λI) w = 0`, proving algebraic multiplicity 1 for the Perron eigenvalue. -/
theorem perron_algebraic_simplicity_jordan_exclusion {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {u v w : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu_eig : ∀ j, matVec (transp A) u j = lam * u j)
    (hv_eig : ∀ i, matVec A v i = lam * v i)
    (hgen : ∀ i, matVec A (fun j => matVec A w j - lam * w j) i =
                 lam * (matVec A w i - lam * w i)) :
    ∀ i, matVec A w i = lam * w i := by
  let y : Fin n → F := fun j => matVec A w j - lam * w j
  rcases perron_real_geometric_simplicity hn hA hv hv_eig hgen with ⟨c, hc⟩
  have hdot_pos : 0 < dot u v := (left_right_eigenvalue_eq hn hu hv hu_eig hv_eig).1
  have hdot_y : dot u y = 0 := by
    have h1 : dot u y = dot u (matVec A w) - lam * dot u w := by
      simp only [dot, y]
      rw [← fsum_mul_left, ← fsum_sub]
      apply fsum_congr; intro i; grind
    rw [h1, dot_matVec_eq_dot_transp]
    have h2 : dot (matVec (transp A) u) w = lam * dot u w := by
      simp only [dot]
      rw [← fsum_mul_left]
      apply fsum_congr; intro i; rw [hu_eig i]; grind
    rw [h2]; grind
  have hdot_cv : dot u y = c * dot u v := by
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i; dsimp only [y]; rw [hc i]; grind
  have hc0 : c = 0 := by
    have hmul : c * dot u v = 0 := by rw [← hdot_cv, hdot_y]
    have hinv := mul_inv_self_pos hdot_pos
    grind
  intro i
  have hi := hc i
  rw [hc0] at hi
  grind

/-- Theorem 14 (Rank-1 Biorthogonal Perron Projection): `P_{ij} = v_i u_j / (u^T v)`
satisfies `P^2 = P`, `A P = λ P`, `P A = λ P`, and `P v = v`. -/
theorem perron_rank1_projection_properties {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {u v : Fin n → F} {lam : F}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu_eig : ∀ j, matVec (transp A) u j = lam * u j)
    (hv_eig : ∀ i, matVec A v i = lam * v i) :
    let d := dot u v
    let P : Fin n → Fin n → F := fun i j => (v i * u j) / d
    (∀ i k, matMul P P i k = P i k) ∧
    (∀ i k, matMul A P i k = lam * P i k) ∧
    (∀ i k, matMul P A i k = lam * P i k) ∧
    (∀ i, matVec P v i = v i) := by
  intro d P
  have hd_pos : 0 < d := (left_right_eigenvalue_eq hn hu hv hu_eig hv_eig).1
  have hdi : d * d⁻¹ = 1 := mul_inv_self_pos hd_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k
    simp only [matMul, P]
    have h1 : fsum (fun j => (v i * u j) / d * ((v j * u k) / d)) =
        ((v i * u k) / d) * (d⁻¹ * fsum (fun j => u j * v j)) := by
      rw [← fsum_mul_left, ← fsum_mul_left]
      apply fsum_congr; intro j
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [h1]
    change ((v i * u k) / d) * (d⁻¹ * d) = (v i * u k) / d
    grind
  · intro i k
    simp only [matMul, P]
    have h1 : fsum (fun j => A i j * ((v j * u k) / d)) =
        (matVec A v i) * (u k / d) := by
      simp only [matVec]
      rw [← fsum_mul_right]
      apply fsum_congr; intro j
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [h1, hv_eig i, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  · intro i k
    simp only [matMul, P]
    have h1 : fsum (fun j => ((v i * u j) / d) * A j k) =
        (v i / d) * (matVec (transp A) u k) := by
      simp only [matVec, transp]
      rw [← fsum_mul_left]
      apply fsum_congr; intro j
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [h1, hu_eig k, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  · intro i
    simp only [matVec, P]
    have h1 : fsum (fun j => (v i * u j) / d * v j) = (v i / d) * fsum (fun j => u j * v j) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro j
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [h1]
    change (v i / d) * d = v i
    exact div_mul_cancel_pos hd_pos

/-- Theorem 15 (Strict Monotonicity of Perron Eigenvalue): If `A₁ ≤ A₂` entrywise with
strict inequality at some `(i₀, j₀)`, then `λ(A₁) < λ(A₂)` strictly. -/
theorem perron_strict_monotonicity {n : Nat} (hn : 0 < n)
    {A1 A2 : Fin n → Fin n → F} {u1 v2 : Fin n → F} {lam1 lam2 : F}
    (hu1 : ∀ i, 0 < u1 i) (hv2 : ∀ i, 0 < v2 i)
    (hu1_eig : ∀ j, matVec (transp A1) u1 j = lam1 * u1 j)
    (hv2_eig : ∀ i, matVec A2 v2 i = lam2 * v2 i)
    (hle : ∀ i j, A1 i j ≤ A2 i j) (hlt : ∃ i0 j0, A1 i0 j0 < A2 i0 j0) :
    lam1 < lam2 := by
  have hdot : 0 < dot u1 v2 :=
    fsum_pos_of_nonneg_ex_pos
      (fun i => mul_nonneg_of_nonneg (le_of_lt_f (hu1 i)) (le_of_lt_f (hv2 i)))
      ⟨⟨0, hn⟩, mul_pos_of_pos (hu1 ⟨0, hn⟩) (hv2 ⟨0, hn⟩)⟩
  have h1 : dot u1 (matVec A1 v2) = lam1 * dot u1 v2 := by
    rw [dot_matVec_eq_dot_transp]
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i; rw [hu1_eig i]; grind
  have h2 : dot u1 (matVec A2 v2) = lam2 * dot u1 v2 := by
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i; rw [hv2_eig i]; grind
  rcases hlt with ⟨i0, j0, hij⟩
  have hstrict_row : ∀ i, matVec A1 v2 i ≤ matVec A2 v2 i := fun i =>
    fsum_le_fsum (fun j => OrderedRing.mul_le_mul_of_nonneg_right (hle i j) (le_of_lt_f (hv2 j)))
  have hstrict_i0 : matVec A1 v2 i0 < matVec A2 v2 i0 := by
    apply fsum_lt_fsum
    · intro j; exact OrderedRing.mul_le_mul_of_nonneg_right (hle i0 j) (le_of_lt_f (hv2 j))
    · exact ⟨j0, by have := mul_pos_of_pos (by grind : 0 < A2 i0 j0 - A1 i0 j0) (hv2 j0); grind⟩
  have hdot_lt : dot u1 (matVec A1 v2) < dot u1 (matVec A2 v2) := by
    apply fsum_lt_fsum
    · intro i; exact OrderedRing.mul_le_mul_of_nonneg_left (hstrict_row i) (le_of_lt_f (hu1 i))
    · exact ⟨i0, by have := mul_pos_of_pos (hu1 i0) (by grind : 0 < matVec A2 v2 i0 - matVec A1 v2 i0); grind⟩
  rw [h1, h2] at hdot_lt
  apply Classical.byContradiction
  intro hnot
  have hmul : 0 ≤ (lam1 - lam2) * dot u1 v2 := mul_nonneg_of_nonneg (by grind) (le_of_lt_f hdot)
  grind

-- ============================================================================
-- SECTION 3: SYMMETRIZATION, LEFT-RIGHT DUALITY, DOOB REVERSIBILITY, SYMMETRY
-- ============================================================================

/-- Theorem 16 (Exact Similarity Symmetrization): For symmetric `K` and `s_i > 0` with
`s_i^2 = w_i`, `S_{ij} = s_i K_{ij} s_j` is symmetric and intertwines `K_w` via `ψ_i = v_i / s_i`. -/
theorem source_weighted_similarity {n : Nat}
    {K : Fin n → Fin n → F} {w s v : Fin n → F}
    (hsym : ∀ i j, K i j = K j i) (hs : ∀ i, 0 < s i) (hsw : ∀ i, s i * s i = w i) :
    let S : Fin n → Fin n → F := fun i j => s i * K i j * s j
    (∀ i j, S i j = S j i) ∧
    (∀ i, matVec S (fun j => v j / s j) i = matVec (sourceWeighted w K) v i / s i) := by
  intro S
  constructor
  · intro i j; simp only [S]; rw [hsym i j]; grind
  · intro i
    simp only [matVec, S, sourceWeighted]
    have h1 : fsum (fun j => s i * K i j * s j * (v j / s j)) =
        s i * fsum (fun j => K i j * v j) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro j
      have hc := div_mul_cancel_pos (hs j) (a := v j)
      have hre : s i * K i j * s j * (v j / s j) = s i * (K i j * ((v j / s j) * s j)) := by grind
      rw [hre, hc]
    have h2 : fsum (fun j => w i * K i j * v j) / s i =
        s i * fsum (fun j => K i j * v j) := by
      have ha : fsum (fun j => w i * K i j * v j) = w i * fsum (fun j => K i j * v j) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
      rw [ha, ← hsw i]
      have hre : s i * s i * fsum (fun j => K i j * v j) =
          (s i * fsum (fun j => K i j * v j)) * s i := by grind
      rw [hre, mul_div_cancel_pos (hs i)]
    rw [h1, h2]

/-- Theorem 17 (Exact Left-Right Perron Duality for `K_w`): If `K` is symmetric and
`K_w v = λ v`, then `u_i = v_i / w_i` is an exact left eigenvector `(u^T K_w)_j = λ u_j`. -/
theorem left_perron_duality_exact {n : Nat}
    {K : Fin n → Fin n → F} {w v : Fin n → F} {lam : F}
    (hsym : ∀ i j, K i j = K j i) (hw : ∀ i, 0 < w i)
    (heig : ∀ i, matVec (sourceWeighted w K) v i = lam * v i) :
    ∀ j, matVec (transp (sourceWeighted w K)) (fun i => v i / w i) j = lam * (v j / w j) := by
  intro j
  simp only [matVec, transp, sourceWeighted]
  have h1 : fsum (fun i => w i * K i j * (v i / w i)) = fsum (fun i => K j i * v i) := by
    apply fsum_congr; intro i
    rw [hsym i j]
    have hc := div_mul_cancel_pos (hw i) (a := v i)
    have hre : w i * K j i * (v i / w i) = K j i * ((v i / w i) * w i) := by grind
    rw [hre, hc]
  have h2 : fsum (fun i => K j i * v i) = (lam * v j) / w j := by
    have he := heig j
    simp only [matVec, sourceWeighted] at he
    have ha : fsum (fun i => w j * K j i * v i) = fsum (fun i => K j i * v i) * w j := by
      rw [← fsum_mul_right]; apply fsum_congr; intro i; grind
    rw [ha] at he
    rw [← he, mul_div_cancel_pos (hw j)]
  rw [h1, h2, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind

/-- Theorem 18 (Doob h-Transform Row Stochasticity): For `A > 0`, `v ≫ 0`, `A v = λ v`,
`P_{ij} = A_{ij} v_j / (λ v_i)` is strictly positive and row-stochastic (`∑_j P_{ij} = 1`). -/
theorem doob_markov_row_stochastic {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (heig : ∀ i, matVec A v i = lam * v i) :
    let P : Fin n → Fin n → F := fun i j => (A i j * v j) / (lam * v i)
    (∀ i j, 0 < P i j) ∧ (∀ i, fsum (P i) = 1) := by
  intro P
  have hlam : 0 < lam := eigenvalue_pos_of_pos_eigenvec hn hA hv heig
  constructor
  · intro i j
    exact div_pos_of_pos (mul_pos_of_pos (hA i j) (hv j)) (mul_pos_of_pos hlam (hv i))
  · intro i
    have hd : 0 < lam * v i := mul_pos_of_pos hlam (hv i)
    have h1 : fsum (P i) = matVec A v i / (lam * v i) := by
      simp only [P, matVec]
      rw [Field.div_eq_mul_inv, ← fsum_mul_right]
      apply fsum_congr; intro j; rw [Field.div_eq_mul_inv]
    rw [h1, heig i, Field.div_eq_mul_inv]
    exact mul_inv_self_pos hd

/-- Theorem 19 (Exact Detailed Balance & Reversibility of Doob Vacuum Chain):
For symmetric `K`, `w ≫ 0`, `K_w v = λ v`, `m_i = v_i^2 / w_i` satisfies exact
detailed balance `m_i P_{ij} = m_j P_{ji}` and stationarity `∑_i m_i P_{ij} = m_j`. -/
theorem doob_detailed_balance_exact {n : Nat} (hn : 0 < n)
    {K : Fin n → Fin n → F} {w v : Fin n → F} {lam : F}
    (hK : ∀ i j, 0 < K i j) (hsym : ∀ i j, K i j = K j i)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (heig : ∀ i, matVec (sourceWeighted w K) v i = lam * v i) :
    let P : Fin n → Fin n → F := fun i j => (sourceWeighted w K i j * v j) / (lam * v i)
    let m : Fin n → F := fun i => (v i * v i) / w i
    (∀ i, 0 < m i) ∧
    (∀ i j, m i * P i j = m j * P j i) ∧
    (∀ j, fsum (fun i => m i * P i j) = m j) := by
  intro P m
  have hA : ∀ i j, 0 < sourceWeighted w K i j := fun i j => mul_pos_of_pos (hw i) (hK i j)
  have hlam : 0 < lam := eigenvalue_pos_of_pos_eigenvec hn hA hv heig
  have hm_pos : ∀ i, 0 < m i := fun i => div_pos_of_pos (mul_pos_of_pos (hv i) (hv i)) (hw i)
  have hdb : ∀ i j, m i * P i j = m j * P j i := by
    intro i j
    simp only [m, P, sourceWeighted]
    have hwi := mul_inv_self_pos (hw i)
    have hwj := mul_inv_self_pos (hw j)
    have hvi := mul_inv_self_pos (hv i)
    have hvj := mul_inv_self_pos (hv j)
    have hli := mul_inv_self_pos hlam
    have h1 : (v i * v i) / w i * ((w i * K i j * v j) / (lam * v i)) =
        K i j * v i * v j * lam⁻¹ := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinv : (lam * v i)⁻¹ = lam⁻¹ * (v i)⁻¹ := by
        have hmul : (lam * v i) * (lam⁻¹ * (v i)⁻¹) = 1 := by grind
        have h0 := mul_inv_self_pos (mul_pos_of_pos hlam (hv i))
        grind
      rw [hinv]; grind
    have h2 : (v j * v j) / w j * ((w j * K j i * v i) / (lam * v j)) =
        K j i * v j * v i * lam⁻¹ := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinv : (lam * v j)⁻¹ = lam⁻¹ * (v j)⁻¹ := by
        have hmul : (lam * v j) * (lam⁻¹ * (v j)⁻¹) = 1 := by grind
        have h0 := mul_inv_self_pos (mul_pos_of_pos hlam (hv j))
        grind
      rw [hinv]; grind
    rw [h1, h2, hsym i j]; grind
  refine ⟨hm_pos, hdb, fun j => ?_⟩
  have hswap : fsum (fun i => m i * P i j) = fsum (fun i => m j * P j i) :=
    fsum_congr (fun i => hdb i j)
  rw [hswap, fsum_mul_left]
  have hst := (doob_markov_row_stochastic hn hA hv heig).2 j
  rw [hst]; grind

/-- Theorem 20 (Self-Adjointness of `K_w` in Weighted Inner Product `L^2(Ω, w^{-1})`):
For symmetric `K` and `w ≫ 0`, `⟨K_w f, g⟩_{w⁻¹} = ⟨f, K_w g⟩_{w⁻¹}`. -/
theorem weighted_inner_product_self_adjoint {n : Nat}
    {K : Fin n → Fin n → F} {w f g : Fin n → F}
    (hsym : ∀ i j, K i j = K j i) (hw : ∀ i, 0 < w i) :
    fsum (fun i => (matVec (sourceWeighted w K) f i * g i) / w i) =
    fsum (fun i => (f i * matVec (sourceWeighted w K) g i) / w i) := by
  have hlhs : fsum (fun i => (matVec (sourceWeighted w K) f i * g i) / w i) =
      fsum (fun i => fsum (fun j => K i j * f j * g i)) := by
    apply fsum_congr; intro i
    simp only [matVec, sourceWeighted]
    have h1 : fsum (fun j => w i * K i j * f j) = w i * fsum (fun j => K i j * f j) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
    rw [h1]
    have h2 : (w i * fsum (fun j => K i j * f j) * g i) / w i =
        fsum (fun j => K i j * f j) * g i := by
      have hre : w i * fsum (fun j => K i j * f j) * g i =
          (fsum (fun j => K i j * f j) * g i) * w i := by grind
      rw [hre, mul_div_cancel_pos (hw i)]
    rw [h2, ← fsum_mul_right]
  have hrhs : fsum (fun i => (f i * matVec (sourceWeighted w K) g i) / w i) =
      fsum (fun i => fsum (fun j => f i * K i j * g j)) := by
    apply fsum_congr; intro i
    simp only [matVec, sourceWeighted]
    have h1 : fsum (fun j => w i * K i j * g j) = w i * fsum (fun j => K i j * g j) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
    rw [h1]
    have h2 : (f i * (w i * fsum (fun j => K i j * g j))) / w i =
        f i * fsum (fun j => K i j * g j) := by
      have hre : f i * (w i * fsum (fun j => K i j * g j)) =
          (f i * fsum (fun j => K i j * g j)) * w i := by grind
      rw [hre, mul_div_cancel_pos (hw i)]
    rw [h2, ← fsum_mul_left]
    apply fsum_congr; intro j; grind
  rw [hlhs, hrhs, fsum_swap]
  apply fsum_congr; intro i
  apply fsum_congr; intro j
  rw [hsym j i]; grind

/-- Theorem 21 (Normalized Vacuum Restoration, Theorem 5.3 with explicit λ):
Setting `T_{ij} = λ⁻¹ A_{ij}` and `Ω_i = v_i / ∑ v`, we have `Ω ≫ 0`, `∑ Ω = 1`, `T Ω = Ω`. -/
theorem normalized_vacuum_equation_restored {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (heig : ∀ i, matVec A v i = lam * v i) :
    let T : Fin n → Fin n → F := fun i j => A i j / lam
    let S : F := fsum v
    let Om : Fin n → F := fun i => v i / S
    (∀ i, 0 < Om i) ∧ fsum Om = 1 ∧ ∀ i, matVec T Om i = Om i := by
  intro T S Om
  have hlam : 0 < lam := eigenvalue_pos_of_pos_eigenvec hn hA hv heig
  have hS : 0 < S :=
    fsum_pos_of_nonneg_ex_pos (fun i => le_of_lt_f (hv i)) ⟨⟨0, hn⟩, hv ⟨0, hn⟩⟩
  refine ⟨fun i => div_pos_of_pos (hv i) hS, ?_, ?_⟩
  · have h1 : fsum Om = fsum (fun i => v i * S⁻¹) :=
      fsum_congr (fun i => Field.div_eq_mul_inv _ _)
    rw [h1, fsum_mul_right]
    exact mul_inv_self_pos hS
  · intro i
    simp only [matVec, T, Om]
    have h1 : fsum (fun j => (A i j / lam) * (v j / S)) =
        (matVec A v i) * (lam⁻¹ * S⁻¹) := by
      simp only [matVec]
      rw [← fsum_mul_right]
      apply fsum_congr; intro j
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [h1, heig i, Field.div_eq_mul_inv]
    have hli := mul_inv_self_pos hlam
    grind

/-- Theorem 22 (Two-Sided Projective Cross-Ratio Blindness): Scaling a strictly positive
kernel on the left by `u` and on the right by `v` leaves the Hilbert cross-ratio identical. -/
theorem cross_ratio_two_sided_blindness {n : Nat}
    {A : Fin n → Fin n → F} {u v : Fin n → F}
    (hA : ∀ i j, 0 < A i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (s1 s2 t1 t2 : Fin n) :
    let B : Fin n → Fin n → F := fun i j => u i * A i j * v j
    (B s1 t1 * B s2 t2) / (B s1 t2 * B s2 t1) =
    (A s1 t1 * A s2 t2) / (A s1 t2 * A s2 t1) := by
  intro B
  simp only [B]
  have hdenA : 0 < A s1 t2 * A s2 t1 := mul_pos_of_pos (hA s1 t2) (hA s2 t1)
  have hdenB : 0 < (u s1 * A s1 t2 * v t2) * (u s2 * A s2 t1 * v t1) :=
    mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (hu s1) (hA s1 t2)) (hv t2))
                   (mul_pos_of_pos (mul_pos_of_pos (hu s2) (hA s2 t1)) (hv t1))
  have hinvA := mul_inv_self_pos hdenA
  have hinvB := mul_inv_self_pos hdenB
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

/-- Theorem 23 (Equivariant Perron Symmetry Theorem): If a bijection `π` preserves a
strictly positive kernel `A`, then every strictly positive Perron eigenvector `v` is
automatically `π`-invariant (`v (π i) = v i`). -/
theorem equivariant_perron_invariance {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (π πInv : Fin n → Fin n)
    (hl : ∀ i, πInv (π i) = i) (hr : ∀ i, π (πInv i) = i)
    (hA : ∀ i j, 0 < A i j) (hinv : ∀ i j, A (π i) (π j) = A i j)
    (hv : ∀ i, 0 < v i) (heig : ∀ i, matVec A v i = lam * v i) :
    ∀ i, v (π i) = v i := by
  let w : Fin n → F := fun i => v (π i)
  have hw_pos : ∀ i, 0 < w i := fun i => hv (π i)
  have hw_eig : ∀ i, matVec A w i = lam * w i := by
    intro i
    simp only [matVec, w]
    have hreindex := fsum_reindex_bijection
      (fun j => A (π i) j * v j) (fun j => A i j * v (π j)) π πInv hl hr
      (fun j => by rw [hinv i j])
    rw [← hreindex]
    exact heig (π i)
  rcases perron_uniqueness_up_to_scale hn hA hv hw_pos heig hw_eig with ⟨_, c, _, hc⟩
  have hsum_w : fsum w = fsum v :=
    (fsum_reindex_bijection v w π πInv hl hr (fun _ => rfl)).symm
  have hsum_c : fsum w = c * fsum v := by
    rw [fsum_congr hc, fsum_mul_left]
  have hsum_pos : 0 < fsum v :=
    fsum_pos_of_nonneg_ex_pos (fun i => le_of_lt_f (hv i)) ⟨⟨0, hn⟩, hv ⟨0, hn⟩⟩
  have hinv_s := mul_inv_self_pos hsum_pos
  have hc1 : c = 1 := by grind
  intro i
  have hi := hc i
  rw [hc1] at hi
  change v (π i) = 1 * v i at hi
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 24 (Equivariant Orbit-Compression Lift): If `A` lumps cleanly onto quotient
orbits `orb : Fin n → Fin m` with compressed kernel `Abar`, then lifting any eigenpair
`(vbar, λ)` of `Abar` via `v i = vbar (orb i)` produces an exact eigenpair of `A`. -/
theorem equivariant_orbit_compression_lift {n m : Nat}
    {A : Fin n → Fin n → F} {Abar : Fin m → Fin m → F}
    (orb : Fin n → Fin m) {vbar : Fin m → F} {lam : F}
    (hlump : ∀ (i : Fin n) (b : Fin m),
      fsum (fun j => if orb j = b then A i j else 0) = Abar (orb i) b)
    (heig : ∀ a, matVec Abar vbar a = lam * vbar a) :
    ∀ i, matVec A (fun j => vbar (orb j)) i = lam * vbar (orb i) := by
  intro i
  simp only [matVec]
  have hpart : ∀ j, A i j * vbar (orb j) =
      fsum (fun b : Fin m => (if orb j = b then A i j else 0) * vbar b) := by
    intro j
    have h1 := fsum_kronecker (orb j) (fun b => A i j * vbar b)
    rw [← h1]
    apply fsum_congr; intro b
    by_cases h : orb j = b
    · rw [ite_t h, ite_t h]; grind
    · rw [ite_f h, ite_f h]; grind
  rw [fsum_congr hpart, fsum_swap]
  have hlump_mul : ∀ b, fsum (fun j => (if orb j = b then A i j else 0) * vbar b) =
      Abar (orb i) b * vbar b := fun b => by
    rw [fsum_mul_right, hlump i b]
  rw [fsum_congr hlump_mul]
  exact heig (orb i)

-- ============================================================================
-- SECTION 4: VARIATIONAL BOUNDS, DIRICHLET-RAYLEIGH, SUSCEPTIBILITY ALGEBRA
-- ============================================================================

/-- Theorem 25 (Row-Sum Collatz Enclosure for `K_w`): If `K` has constant row sum `Z > 0`
and `w_min ≤ w_i ≤ w_max`, then `w_min * Z ≤ λ(K_w) ≤ w_max * Z`. -/
theorem row_sum_collatz_enclosure_Kw {n : Nat} (hn : 0 < n)
    {K : Fin n → Fin n → F} {w v : Fin n → F} {lam Z wmin wmax : F}
    (hK : ∀ i j, 0 < K i j) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hZ : ∀ i, fsum (K i) = Z) (hZ_pos : 0 < Z)
    (hbounds : ∀ i, wmin ≤ w i ∧ w i ≤ wmax)
    (heig : ∀ i, matVec (sourceWeighted w K) v i = lam * v i) :
    wmin * Z ≤ lam ∧ lam ≤ wmax * Z := by
  have hA : ∀ i j, 0 < sourceWeighted w K i j := fun i j => mul_pos_of_pos (hw i) (hK i j)
  have h1_pos : ∀ _ : Fin n, (0 : F) < 1 := fun _ => OrderedRing.zero_lt_one
  have hrow : ∀ i, matVec (sourceWeighted w K) (fun _ => 1) i = w i * Z := by
    intro i
    simp only [matVec, sourceWeighted]
    have h1 : fsum (fun j => w i * K i j * 1) = w i * fsum (K i) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
    rw [h1, hZ i]
  apply collatz_wielandt_enclosure hn hA hv h1_pos heig
  · intro i; rw [hrow i]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hbounds i).1 (le_of_lt_f hZ_pos)
    grind
  · intro i; rw [hrow i]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hbounds i).2 (le_of_lt_f hZ_pos)
    grind

/-- Theorem 26 (Exact Dirichlet-Form Identity & Rayleigh-Quotient Upper Bound):
For ANY symmetric `S > 0` with positive eigenpair `(ψ, λ)` and ANY `φ`,
`λ ⟨φ, φ⟩ - ⟨φ, S φ⟩ = (1/2) ∑_{i,j} S_{ij} ψ_i ψ_j (φ_i/ψ_i - φ_j/ψ_j)^2 ≥ 0`,
hence `⟨φ, S φ⟩ ≤ λ ⟨φ, φ⟩` over ANY ordered field (zero spectral theorem needed!). -/
theorem dirichlet_form_rayleigh_bound {n : Nat}
    {S : Fin n → Fin n → F} {psi phi : Fin n → F} {lam : F}
    (hS : ∀ i j, 0 < S i j) (hsym : ∀ i j, S i j = S j i)
    (hpsi : ∀ i, 0 < psi i) (heig : ∀ i, matVec S psi i = lam * psi i) :
    dot phi (matVec S phi) ≤ lam * dot phi phi := by
  let D : F := fsum (fun i => fsum (fun j =>
    S i j * psi i * psi j * ((phi i / psi i - phi j / psi j) * (phi i / psi i - phi j / psi j))))
  have hD_nonneg : 0 ≤ D := by
    apply fsum_nonneg; intro i
    apply fsum_nonneg; intro j
    have hc : 0 ≤ S i j * psi i * psi j :=
      mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (le_of_lt_f (hS i j)) (le_of_lt_f (hpsi i)))
        (le_of_lt_f (hpsi j))
    exact mul_nonneg_of_nonneg hc (sq_nonneg_val _)
  have hexp : ∀ i j,
      S i j * psi i * psi j * ((phi i / psi i - phi j / psi j) * (phi i / psi i - phi j / psi j)) =
      S i j * psi j * (phi i * phi i / psi i) + S i j * psi i * (phi j * phi j / psi j) -
      (2 : F) * (phi i * (S i j * phi j)) := by
    intro i j
    have hi := mul_inv_self_pos (hpsi i)
    have hj := mul_inv_self_pos (hpsi j)
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind
  have hterm1 : fsum (fun i => fsum (fun j => S i j * psi j * (phi i * phi i / psi i))) =
      lam * dot phi phi := by
    simp only [dot]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    rw [fsum_mul_right]
    change matVec S psi i * (phi i * phi i / psi i) = lam * (phi i * phi i)
    rw [heig i]
    have hi := mul_inv_self_pos (hpsi i)
    rw [Field.div_eq_mul_inv]; grind
  have hterm2 : fsum (fun i => fsum (fun j => S i j * psi i * (phi j * phi j / psi j))) =
      lam * dot phi phi := by
    rw [fsum_swap]
    have hcongr : fsum (fun j => fsum (fun i => S i j * psi i * (phi j * phi j / psi j))) =
        fsum (fun j => fsum (fun i => S j i * psi i * (phi j * phi j / psi j))) := by
      apply fsum_congr; intro j; apply fsum_congr; intro i; rw [hsym i j]
    rw [hcongr]
    exact hterm1
  have hterm3 : fsum (fun i => fsum (fun j => (2 : F) * (phi i * (S i j * phi j)))) =
      (2 : F) * dot phi (matVec S phi) := by
    simp only [dot, matVec]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    rw [← fsum_mul_left, ← fsum_mul_left]
  have hD_eq : D = (2 : F) * (lam * dot phi phi - dot phi (matVec S phi)) := by
    have h1 : D = fsum (fun i => fsum (fun j =>
        (S i j * psi j * (phi i * phi i / psi i) + S i j * psi i * (phi j * phi j / psi j)) -
        (2 : F) * (phi i * (S i j * phi j)))) := by
      apply fsum_congr; intro i; apply fsum_congr; intro j; exact hexp i j
    rw [h1]
    have h2 : ∀ i, fsum (fun j =>
        (S i j * psi j * (phi i * phi i / psi i) + S i j * psi i * (phi j * phi j / psi j)) -
        (2 : F) * (phi i * (S i j * phi j))) =
        (fsum (fun j => S i j * psi j * (phi i * phi i / psi i)) +
         fsum (fun j => S i j * psi i * (phi j * phi j / psi j))) -
        fsum (fun j => (2 : F) * (phi i * (S i j * phi j))) := fun i => by
      rw [fsum_sub, fsum_add]
    rw [fsum_congr h2, fsum_sub, fsum_add, hterm1, hterm2, hterm3]
    grind
  rw [hD_eq] at hD_nonneg
  have h02 : (0 : F) < 2 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  apply Classical.byContradiction
  intro hnot
  have hneg : 0 < (2 : F) * (dot phi (matVec S phi) - lam * dot phi phi) :=
    mul_pos_of_pos h02 (by grind)
  grind

/-- Theorem 27 (Frobenius-Rayleigh Lower Bound for `K_w`): For symmetric `K > 0` and
`w = s^2 > 0`, `(∑_{i,j} w_i w_j K_{ij}) / (∑_i w_i) ≤ λ(K_w)`. -/
theorem frobenius_rayleigh_lower_bound {n : Nat} (hn : 0 < n)
    {K : Fin n → Fin n → F} {w s v : Fin n → F} {lam : F}
    (hK : ∀ i j, 0 < K i j) (hsym : ∀ i j, K i j = K j i)
    (hs : ∀ i, 0 < s i) (hsw : ∀ i, s i * s i = w i) (hv : ∀ i, 0 < v i)
    (heig : ∀ i, matVec (sourceWeighted w K) v i = lam * v i) :
    fsum (fun i => fsum (fun j => w i * w j * K i j)) / fsum w ≤ lam := by
  let S : Fin n → Fin n → F := fun i j => s i * K i j * s j
  let psi : Fin n → F := fun i => v i / s i
  have hsim := source_weighted_similarity hsym hs hsw (v := v)
  have hS_pos : ∀ i j, 0 < S i j := fun i j =>
    mul_pos_of_pos (mul_pos_of_pos (hs i) (hK i j)) (hs j)
  have hpsi_pos : ∀ i, 0 < psi i := fun i => div_pos_of_pos (hv i) (hs i)
  have hpsi_eig : ∀ i, matVec S psi i = lam * psi i := fun i => by
    have h1 := hsim.2 i
    rw [heig i] at h1
    change matVec S psi i = (lam * v i) / s i at h1
    rw [h1]; dsimp only [psi]
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hray := dirichlet_form_rayleigh_bound hS_pos hsim.1 hpsi_pos hpsi_eig (phi := s)
  have hdot_ss : dot s s = fsum w := fsum_congr (fun i => hsw i)
  have hdot_Sss : dot s (matVec S s) = fsum (fun i => fsum (fun j => w i * w j * K i j)) := by
    simp only [dot, matVec, S]
    apply fsum_congr; intro i
    rw [← fsum_mul_left]
    apply fsum_congr; intro j
    rw [← hsw i, ← hsw j]; grind
  rw [hdot_ss, hdot_Sss] at hray
  have hw_pos : ∀ i, 0 < w i := fun i => by rw [← hsw i]; exact mul_pos_of_pos (hs i) (hs i)
  have hsum_w : 0 < fsum w :=
    fsum_pos_of_nonneg_ex_pos (fun i => le_of_lt_f (hw_pos i)) ⟨⟨0, hn⟩, hw_pos ⟨0, hn⟩⟩
  have hdiv := div_le_div_of_nonneg_right hray hsum_w
  rw [mul_div_cancel_pos hsum_w] at hdiv
  exact hdiv

/-- Theorem 28 (Exact Susceptibility-Resolvent Coefficient Identity):
`((λ₁ + λ_k) / (2 λ₁)) * (1 + (λ₁ + λ_k) / (λ₁ - λ_k)) = (λ₁ + λ_k) / (λ₁ - λ_k)`
and monotonicity `1 < (λ₁ + λ_k)/(λ₁ - λ_k) ≤ (λ₁ + λ₂)/(λ₁ - λ₂)` for `0 < λ_k ≤ λ₂ < λ₁`. -/
theorem susceptibility_resolvent_identity {lam1 lam2 lamk : F}
    (h1 : 0 < lam1) (hk : 0 < lamk) (hk2 : lamk ≤ lam2) (h21 : lam2 < lam1) :
    ((lam1 + lamk) / ((2 : F) * lam1)) * (1 + (lam1 + lamk) / (lam1 - lamk)) =
      (lam1 + lamk) / (lam1 - lamk) ∧
    (1 : F) < (lam1 + lamk) / (lam1 - lamk) ∧
    (lam1 + lamk) / (lam1 - lamk) ≤ (lam1 + lam2) / (lam1 - lam2) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h02 : (0 : F) < 2 := by grind
  have h2l1 : 0 < (2 : F) * lam1 := mul_pos_of_pos h02 h1
  have hdk : 0 < lam1 - lamk := by grind
  have hd2 : 0 < lam1 - lam2 := by grind
  have hi1 := mul_inv_self_pos h2l1
  have hik := mul_inv_self_pos hdk
  refine ⟨?_, ?_, ?_⟩
  · rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hsum : 1 + (lam1 + lamk) * (lam1 - lamk)⁻¹ = ((2 : F) * lam1) * (lam1 - lamk)⁻¹ := by grind
    rw [hsum]; grind
  · have hlt : lam1 - lamk < lam1 + lamk := by grind
    have hd := div_lt_div_of_pos_right hlt hdk
    have hone : (lam1 - lamk) / (lam1 - lamk) = 1 := by rw [Field.div_eq_mul_inv]; exact hik
    rw [hone] at hd; exact hd
  · have hdiff : (lam1 + lam2) / (lam1 - lam2) - (lam1 + lamk) / (lam1 - lamk) =
        ((2 : F) * lam1 * (lam2 - lamk)) / ((lam1 - lam2) * (lam1 - lamk)) := by
      have hi2 := mul_inv_self_pos hd2
      have hprod := mul_pos_of_pos hd2 hdk
      have hip := mul_inv_self_pos hprod
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinvp : ((lam1 - lam2) * (lam1 - lamk))⁻¹ = (lam1 - lam2)⁻¹ * (lam1 - lamk)⁻¹ := by
        have hm : ((lam1 - lam2) * (lam1 - lamk)) * ((lam1 - lam2)⁻¹ * (lam1 - lamk)⁻¹) = 1 := by grind
        grind
      rw [hinvp]; grind
    have hnum : 0 ≤ (2 : F) * lam1 * (lam2 - lamk) :=
      mul_nonneg_of_nonneg (by grind) (by grind)
    have hden : 0 < (lam1 - lam2) * (lam1 - lamk) := mul_pos_of_pos hd2 hdk
    have hnonneg : 0 ≤ ((2 : F) * lam1 * (lam2 - lamk)) / ((lam1 - lam2) * (lam1 - lamk)) := by
      rw [Field.div_eq_mul_inv]
      exact mul_nonneg_of_nonneg hnum (le_of_lt_f (inv_pos_of_pos hden))
    grind

/-- Theorem 29 (Susceptibility-to-Spectral-Gap Inversion): From `V > 0`, `λ₂ < λ₁`,
`λ₁ > 0`, and `V ≤ χ ≤ ((λ₁ + λ₂)/(λ₁ - λ₂)) * V`, it follows that `(χ - V)/(χ + V) ≤ λ₂ / λ₁`. -/
theorem susceptibility_spectral_gap_inversion {lam1 lam2 V chi : F}
    (h1 : 0 < lam1) (h21 : lam2 < lam1) (hV : 0 < V) (hchi : V ≤ chi)
    (hub : chi ≤ ((lam1 + lam2) / (lam1 - lam2)) * V) :
    (chi - V) / (chi + V) ≤ lam2 / lam1 := by
  have hd : 0 < lam1 - lam2 := by grind
  have hsum : 0 < chi + V := by grind
  have hmul_d : chi * (lam1 - lam2) ≤ (lam1 + lam2) * V := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right hub (le_of_lt_f hd)
    have hre : ((lam1 + lam2) / (lam1 - lam2)) * V * (lam1 - lam2) =
        (((lam1 + lam2) / (lam1 - lam2)) * (lam1 - lam2)) * V := by grind
    rw [hre, div_mul_cancel_pos hd] at h; exact h
  have hden : 0 < (chi + V) * lam1 := mul_pos_of_pos hsum h1
  have hdiff : lam2 / lam1 - (chi - V) / (chi + V) =
      (lam2 * (chi + V) - (chi - V) * lam1) / ((chi + V) * lam1) := by
    have hi1 := mul_inv_self_pos h1
    have his := mul_inv_self_pos hsum
    have hip := mul_inv_self_pos hden
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hinvp : ((chi + V) * lam1)⁻¹ = (chi + V)⁻¹ * lam1⁻¹ := by
      have hm : ((chi + V) * lam1) * ((chi + V)⁻¹ * lam1⁻¹) = 1 := by grind
      grind
    rw [hinvp]; grind
  have hnonneg : 0 ≤ (lam2 * (chi + V) - (chi - V) * lam1) / ((chi + V) * lam1) := by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg_of_nonneg (by grind) (le_of_lt_f (inv_pos_of_pos hden))
  grind

-- ============================================================================
-- SECTION 5: EXACT Z_2 COUPLED-SLICE MODELS (L = 2 AND L = 3) & WITNESSES
-- ============================================================================

/-- Hamming distance between two 2-bit configurations (`0=(+,+), 1=(+,-), 2=(-,+), 3=(-,-)`). -/
def ham2 (i j : Fin 4) : Nat :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 2
  | _, _ => 1

/-- Decoupled `L = 2` transfer kernel `K_{2,β}(σ, τ) = t^{2 - 2 d_H(σ, τ)}` (`t = e^β > 0`). -/
def K_L2 (t : F) (i j : Fin 4) : F :=
  match ham2 i j with
  | 0 => t * t
  | 1 => 1
  | _ => (t * t)⁻¹

/-- Coupled `L = 2` weight with `w_+` on ferromagnetic `{++, --}` and `w_-` on `{+-, -+}`. -/
def w_L2 (wp wm : F) (i : Fin 4) : F :=
  match i.val with
  | 0 => wp
  | 3 => wp
  | _ => wm

/-- Theorem 30 (L=2 Decoupled Constant Row Sum & Coupled Uniform-Vacuum Breakdown):
For all `t > 0`, `K_{2,β}` is symmetric with constant row sum `(t + t⁻¹)^2`, whereas
switching on `w_+ ≠ w_-` destroys row-sum constancy. -/
theorem z2_L2_decoupled_and_coupled_breakdown {t wp wm : F} (ht : 0 < t) :
    (∀ i j, K_L2 t i j = K_L2 t j i) ∧
    (∀ i, fsum (K_L2 t i) = (t + t⁻¹) * (t + t⁻¹)) ∧
    (wp ≠ wm → matVec (sourceWeighted (w_L2 wp wm) (K_L2 t)) (fun _ => 1) ⟨0, by omega⟩ ≠
               matVec (sourceWeighted (w_L2 wp wm) (K_L2 t)) (fun _ => 1) ⟨1, by omega⟩) := by
  have hti := mul_inv_self_pos ht
  have ht2 : 0 < t * t := mul_pos_of_pos ht ht
  have hti2 : (t * t)⁻¹ = t⁻¹ * t⁻¹ := by
    have hm : (t * t) * (t⁻¹ * t⁻¹) = 1 := by grind
    have h0 := mul_inv_self_pos ht2
    grind
  have hrow : ∀ i : Fin 4, fsum (K_L2 t i) = (t + t⁻¹) * (t + t⁻¹) := by
    apply forall_fin4 <;> (simp only [fsum, Fin.val_castSucc, K_L2, ham2]; rw [hti2]; grind)
  refine ⟨?_, hrow, ?_⟩
  · apply forall_fin4 <;> (apply forall_fin4 <;> rfl)
  · intro hne heq
    have hZ_pos : 0 < (t + t⁻¹) * (t + t⁻¹) :=
      mul_pos_of_pos (by have := inv_pos_of_pos ht; grind) (by have := inv_pos_of_pos ht; grind)
    have h0 : matVec (sourceWeighted (w_L2 wp wm) (K_L2 t)) (fun _ => 1) ⟨0, by omega⟩ =
        wp * ((t + t⁻¹) * (t + t⁻¹)) := by
      simp only [matVec, sourceWeighted, w_L2]
      have h1 : fsum (fun j : Fin 4 => wp * K_L2 t ⟨0, by omega⟩ j * 1) =
          wp * fsum (K_L2 t ⟨0, by omega⟩) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
      rw [h1, hrow ⟨0, by omega⟩]
    have h1 : matVec (sourceWeighted (w_L2 wp wm) (K_L2 t)) (fun _ => 1) ⟨1, by omega⟩ =
        wm * ((t + t⁻¹) * (t + t⁻¹)) := by
      simp only [matVec, sourceWeighted, w_L2]
      have h2 : fsum (fun j : Fin 4 => wm * K_L2 t ⟨1, by omega⟩ j * 1) =
          wm * fsum (K_L2 t ⟨1, by omega⟩) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
      rw [h2, hrow ⟨1, by omega⟩]
    rw [h0, h1] at heq
    have hZi := mul_inv_self_pos hZ_pos
    apply hne; grind

/-- Theorem 31 (L=2 Exact 4x4 Rational Perron Witness at `t = 2, w_+ = 7, w_- = 3`):
Exact Perron eigenpair `v = (7, 2, 2, 7)`, `λ₁ = 135/4`, exact odd-sector eigenvector
`v_odd = (1, 0, 0, -1)` with `λ₂ = 105/4`, strict Frobenius-Rayleigh improvement
`661/20 < 135/4`, and exact spectral gap `7/9 < 15/17`. -/
theorem z2_L2_exact_rational_witness :
    let t : F := 2
    let Kw := sourceWeighted (w_L2 (7 : F) 3) (K_L2 t)
    let v : Fin 4 → F := fun i => match i.val with | 0 => 7 | 3 => 7 | _ => 2
    let lam1 : F := 135 / 4
    let vodd : Fin 4 → F := fun i => match i.val with | 0 => 1 | 3 => -1 | _ => 0
    let lam2 : F := 105 / 4
    (∀ i, 0 < v i) ∧
    (∀ i, matVec Kw v i = lam1 * v i) ∧
    (∀ i, matVec Kw vodd i = lam2 * vodd i) ∧
    ((661 : F) / 20 < lam1) ∧
    (lam2 / lam1 = (7 : F) / 9) ∧
    (lam2 / lam1 < (15 : F) / 17) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h4i := mul_inv_self_pos (by grind : (0 : F) < 4)
  have h20i := mul_inv_self_pos (by grind : (0 : F) < 20)
  have h9i := mul_inv_self_pos (by grind : (0 : F) < 9)
  have h17i := mul_inv_self_pos (by grind : (0 : F) < 17)
  have h135i := mul_inv_self_pos (by grind : (0 : F) < 135)
  have h22 : ((2 : F) * 2)⁻¹ = (4 : F)⁻¹ := by congr 1; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply forall_fin4 <;> (dsimp; grind)
  · apply forall_fin4 <;> (simp only [matVec, fsum, Fin.val_castSucc, sourceWeighted, w_L2, K_L2, ham2]; rw [Field.div_eq_mul_inv, h22]; grind)
  · apply forall_fin4 <;> (simp only [matVec, fsum, Fin.val_castSucc, sourceWeighted, w_L2, K_L2, ham2]; rw [Field.div_eq_mul_inv, h22]; grind)
  · have hd := div_lt_div_of_pos_right (by grind : (661 : F) < 675) (by grind : (0 : F) < 20)
    have heq : (675 : F) / 20 = 135 / 4 := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [heq] at hd; exact hd
  · rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hinv : ((135 : F) * (4 : F)⁻¹)⁻¹ = (4 : F) * (135 : F)⁻¹ := by
      have hm : ((135 : F) * (4 : F)⁻¹) * ((4 : F) * (135 : F)⁻¹) = 1 := by grind
      have hc := mul_inv_self_pos (mul_pos_of_pos (by grind : (0 : F) < 135) (inv_pos_of_pos (by grind : (0 : F) < 4)))
      grind
    rw [hinv]; grind
  · have hpos : (0 : F) < (15 : F) / 17 - (7 : F) / 9 := by
      have heq : (15 : F) / 17 - (7 : F) / 9 = (16 : F) / 153 := by
        have h153i := mul_inv_self_pos (by grind : (0 : F) < 153)
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      rw [heq]; exact div_pos_of_pos (by grind) (by grind)
    have hrat : ((105 : F) / 4) / ((135 : F) / 4) = (7 : F) / 9 := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinv : ((135 : F) * (4 : F)⁻¹)⁻¹ = (4 : F) * (135 : F)⁻¹ := by
        have hm : ((135 : F) * (4 : F)⁻¹) * ((4 : F) * (135 : F)⁻¹) = 1 := by grind
        have hc := mul_inv_self_pos (mul_pos_of_pos (by grind : (0 : F) < 135) (inv_pos_of_pos (by grind : (0 : F) < 4)))
        grind
      rw [hinv]; grind
    rw [hrat]; grind

/-- Hamming distance between two 3-bit configurations (`0=(+,+,+), 7=(-,-,-)`). -/
def pop3 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | _ => 3

def ham3 (i j : Fin 8) : Nat :=
  match i.val, j.val with
  | 0, b => pop3 b
  | 1, b => match b with | 1 => 0 | 0 | 3 | 5 => 1 | 2 | 4 | 7 => 2 | _ => 3
  | 2, b => match b with | 2 => 0 | 0 | 3 | 6 => 1 | 1 | 4 | 7 => 2 | _ => 3
  | 3, b => match b with | 3 => 0 | 1 | 2 | 7 => 1 | 0 | 5 | 6 => 2 | _ => 3
  | 4, b => match b with | 4 => 0 | 0 | 5 | 6 => 1 | 1 | 2 | 7 => 2 | _ => 3
  | 5, b => match b with | 5 => 0 | 1 | 4 | 7 => 1 | 0 | 3 | 6 => 2 | _ => 3
  | 6, b => match b with | 6 => 0 | 2 | 4 | 7 => 1 | 0 | 3 | 5 => 2 | _ => 3
  | _, b => match b with | 7 => 0 | 3 | 5 | 6 => 1 | 1 | 2 | 4 => 2 | _ => 3

/-- Decoupled `L = 3` transfer kernel `K_{3,β}(σ, τ) = t^{3 - 2 d_H(σ, τ)}`. -/
def K_L3 (t : F) (i j : Fin 8) : F :=
  match ham3 i j with
  | 0 => t * t * t
  | 1 => t
  | 2 => t⁻¹
  | _ => (t * t * t)⁻¹

/-- Coupled `L = 3` ring weight: `w3` on `{+++, ---}` (`idx ∈ {0, 7}`), `w1` on the 6 frustrated states. -/
def w_L3 (w3 w1 : F) (i : Fin 8) : F :=
  match i.val with
  | 0 => w3
  | 7 => w3
  | _ => w1

/-- Theorem 32 (L=3 Exact 8x8 Decoupled Row Sum and Symmetry):
For all `t > 0`, `K_{3,β}` is symmetric with constant row sum `(t + t⁻¹)^3`. -/
theorem z2_L3_decoupled_row_sum {t : F} (ht : 0 < t) :
    (∀ i j, K_L3 t i j = K_L3 t j i) ∧
    (∀ i, fsum (K_L3 t i) = (t + t⁻¹) * (t + t⁻¹) * (t + t⁻¹)) := by
  have hti := mul_inv_self_pos ht
  have ht3 : 0 < t * t * t := mul_pos_of_pos (mul_pos_of_pos ht ht) ht
  have hti3 : (t * t * t)⁻¹ = t⁻¹ * t⁻¹ * t⁻¹ := by
    have hm : (t * t * t) * (t⁻¹ * t⁻¹ * t⁻¹) = 1 := by grind
    have h0 := mul_inv_self_pos ht3
    grind
  constructor
  · apply forall_fin8 <;> (apply forall_fin8 <;> rfl)
  · apply forall_fin8 <;> (simp only [fsum, Fin.val_castSucc, K_L3, ham3, pop3]; rw [hti3]; grind)

/-- Theorem 33 (L=3 Exact 8x8 Coupled-Ring Rational Perron Witness at `t = 2, w3 = 3, w1 = 1`):
Full 8x8 exact Perron eigenpair `v|_{O_3} = 6, v|_{O_1} = 1`, `λ₁ = 225/8`, exact left Perron
`u|_{O_3} = 2, u|_{O_1} = 1`, exact reversible measure normalization `∑ v^2/w = 30`, and exact
Pythagorean discriminant `90^2 + 120^2 = 150^2`. -/
theorem z2_L3_ring_exact_perron_witness_8x8 :
    let t : F := 2
    let Kw := sourceWeighted (w_L3 (3 : F) 1) (K_L3 t)
    let v : Fin 8 → F := fun i => match i.val with | 0 => 6 | 7 => 6 | _ => 1
    let u : Fin 8 → F := fun i => match i.val with | 0 => 2 | 7 => 2 | _ => 1
    let lam1 : F := 225 / 8
    (∀ i, 0 < v i) ∧
    (∀ i, matVec Kw v i = lam1 * v i) ∧
    (∀ j, matVec (transp Kw) u j = lam1 * u j) ∧
    (fsum (fun i => (v i * v i) / w_L3 (3 : F) 1 i) = 30) ∧
    ((90 : F) * 90 + 120 * 120 = 150 * 150) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2i := mul_inv_self_pos (by grind : (0 : F) < 2)
  have h3i := mul_inv_self_pos (by grind : (0 : F) < 3)
  have h8i := mul_inv_self_pos (by grind : (0 : F) < 8)
  have h23 : ((2 : F) * 2 * 2)⁻¹ = (8 : F)⁻¹ := by congr 1; grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply forall_fin8 <;> (dsimp; grind)
  · apply forall_fin8 <;> (simp only [matVec, fsum, Fin.val_castSucc, sourceWeighted, w_L3, K_L3, ham3, pop3]; rw [Field.div_eq_mul_inv, h23]; grind)
  · apply forall_fin8 <;> (simp only [matVec, transp, fsum, Fin.val_castSucc, sourceWeighted, w_L3, K_L3, ham3, pop3]; rw [Field.div_eq_mul_inv, h23]; grind)
  · simp only [fsum, Fin.val_castSucc, w_L3, Field.div_eq_mul_inv]; grind
  · grind

/-- Theorem 34 (L=3 Exact Standard S_3-Irrep Eigenvalues for ALL `t > 0, w3, w1 > 0`):
Explicit eigenvectors in the 2D odd and even standard `S_3`-irreps vanish on `O_3` and carry
exact eigenvalues `w1 (t - t⁻¹)(t + t⁻¹)^2` and `w1 (t - t⁻¹)^2(t + t⁻¹)`. -/
theorem z2_L3_standard_irrep_exact_eigenvalues {t w3 w1 : F} (ht : 0 < t) :
    let Kw := sourceWeighted (w_L3 w3 w1) (K_L3 t)
    let e_odd : Fin 8 → F := fun i =>
      match i.val with | 1 => -1 | 5 => -1 | 2 => 1 | 6 => 1 | _ => 0
    let e_even : Fin 8 → F := fun i =>
      match i.val with | 1 => -1 | 6 => -1 | 2 => 1 | 5 => 1 | _ => 0
    (∀ i, matVec Kw e_odd i = (w1 * (t - t⁻¹) * (t + t⁻¹) * (t + t⁻¹)) * e_odd i) ∧
    (∀ i, matVec Kw e_even i = (w1 * (t - t⁻¹) * (t - t⁻¹) * (t + t⁻¹)) * e_even i) := by
  have hti := mul_inv_self_pos ht
  have ht3 : 0 < t * t * t := mul_pos_of_pos (mul_pos_of_pos ht ht) ht
  have hti3 : (t * t * t)⁻¹ = t⁻¹ * t⁻¹ * t⁻¹ := by
    have hm : (t * t * t) * (t⁻¹ * t⁻¹ * t⁻¹) = 1 := by grind
    have h0 := mul_inv_self_pos ht3
    grind
  constructor
  · apply forall_fin8 <;> (simp only [matVec, fsum, Fin.val_castSucc, sourceWeighted, w_L3, K_L3, ham3, pop3]; rw [hti3]; grind)
  · apply forall_fin8 <;> (simp only [matVec, fsum, Fin.val_castSucc, sourceWeighted, w_L3, K_L3, ham3, pop3]; rw [hti3]; grind)

/-- Theorem 35 (Exact Extremal Cross-Ratio & Hopf Contraction Bound at `L = 2, 3`):
At the extremal pair `(+++, ---)` the projective cross-ratio equals `t^{4L}` identically,
and for all `t > 1` the Hopf contraction factor `(t^{2L} - 1)/(t^{2L} + 1)` lies strictly in `(0, 1)`. -/
theorem hopf_cross_ratio_extremal_L2_L3 {t : F} (ht : 1 < t) :
    let R2 := (K_L2 t ⟨0, by omega⟩ ⟨0, by omega⟩ * K_L2 t ⟨3, by omega⟩ ⟨3, by omega⟩) /
              (K_L2 t ⟨0, by omega⟩ ⟨3, by omega⟩ * K_L2 t ⟨3, by omega⟩ ⟨0, by omega⟩)
    let R3 := (K_L3 t ⟨0, by omega⟩ ⟨0, by omega⟩ * K_L3 t ⟨7, by omega⟩ ⟨7, by omega⟩) /
              (K_L3 t ⟨0, by omega⟩ ⟨7, by omega⟩ * K_L3 t ⟨7, by omega⟩ ⟨0, by omega⟩)
    let t2 := t * t
    let t4 := t2 * t2
    let t6 := t4 * t2
    R2 = t4 * t4 ∧ R3 = t6 * t6 ∧
    (0 : F) < (t4 - 1) / (t4 + 1) ∧ (t4 - 1) / (t4 + 1) < 1 ∧
    (0 : F) < (t6 - 1) / (t6 + 1) ∧ (t6 - 1) / (t6 + 1) < 1 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have ht_pos : 0 < t := by grind
  have ht2_gt1 : 1 < t * t := by
    have h1 := mul_pos_of_pos (by grind : 0 < t - 1) ht_pos
    grind
  have ht4_gt1 : 1 < (t * t) * (t * t) := by
    have h1 := mul_pos_of_pos (by grind : 0 < t * t - 1) (by grind : 0 < t * t)
    grind
  have ht6_gt1 : 1 < ((t * t) * (t * t)) * (t * t) := by
    have h1 := mul_pos_of_pos (by grind : 0 < (t * t) * (t * t) - 1) (by grind : 0 < t * t)
    grind
  have ht2_pos : 0 < t * t := by grind
  have ht3_pos : 0 < t * t * t := mul_pos_of_pos ht2_pos ht_pos
  have hi2 := mul_inv_self_pos ht2_pos
  have hi3 := mul_inv_self_pos ht3_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [K_L2, ham2]
    rw [Field.div_eq_mul_inv]
    have hinv : ((t * t)⁻¹ * (t * t)⁻¹)⁻¹ = (t * t) * (t * t) := by
      have hm : ((t * t)⁻¹ * (t * t)⁻¹) * ((t * t) * (t * t)) = 1 := by grind
      have hc := mul_inv_self_pos (mul_pos_of_pos (inv_pos_of_pos ht2_pos) (inv_pos_of_pos ht2_pos))
      grind
    rw [hinv]
  · simp only [K_L3, ham3, pop3]
    rw [Field.div_eq_mul_inv]
    have hinv : ((t * t * t)⁻¹ * (t * t * t)⁻¹)⁻¹ = (t * t * t) * (t * t * t) := by
      have hm : ((t * t * t)⁻¹ * (t * t * t)⁻¹) * ((t * t * t) * (t * t * t)) = 1 := by grind
      have hc := mul_inv_self_pos (mul_pos_of_pos (inv_pos_of_pos ht3_pos) (inv_pos_of_pos ht3_pos))
      grind
    rw [hinv]; grind
  · exact div_pos_of_pos (by grind) (by grind)
  · have hd := div_lt_div_of_pos_right (by grind : (t * t) * (t * t) - 1 < (t * t) * (t * t) + 1)
      (by grind : (0 : F) < (t * t) * (t * t) + 1)
    have hone : ((t * t) * (t * t) + 1) / ((t * t) * (t * t) + 1) = 1 := by
      rw [Field.div_eq_mul_inv]; exact mul_inv_self_pos (by grind)
    rw [hone] at hd; exact hd
  · exact div_pos_of_pos (by grind) (by grind)
  · have hd := div_lt_div_of_pos_right
      (by grind : ((t * t) * (t * t)) * (t * t) - 1 < ((t * t) * (t * t)) * (t * t) + 1)
      (by grind : (0 : F) < ((t * t) * (t * t)) * (t * t) + 1)
    have hone : (((t * t) * (t * t)) * (t * t) + 1) / (((t * t) * (t * t)) * (t * t) + 1) = 1 := by
      rw [Field.div_eq_mul_inv]; exact mul_inv_self_pos (by grind)
    rw [hone] at hd; exact hd

end OrderedFieldCore

end PerronSliceVacuum
