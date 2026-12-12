import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Semple–Steel reconstruction in the linear range

Standalone research formalization. Lean 4.33.1 and Mathlib v4.33.1.
The principal results are SempleSteel.linear_range and SempleSteel.reduction.
The second result is an equivalence. It does not prove SharpThreshold.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## 1. Core -/

/-! A phylogenetic tree is represented by its internal tree and a map
from labels to their neighbours. The root orients edges only. -/
namespace SempleSteel

structure Core (V : Type) where
  root : V
  up : V → V
  depth : V → ℕ
  fixed : up root = root
  decreases : ∀ x, x ≠ root → depth (up x) < depth x

namespace Core
variable {V W : Type} (T : Core V) {x y : V}

def Adj (x y : V) : Prop :=
  (x ≠ T.root ∧ T.up x = y) ∨ (y ≠ T.root ∧ T.up y = x)

theorem flip (h : T.Adj x y) : T.Adj y x := Or.symm h

theorem ne_of_adj (h : T.Adj x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h <;> exact (T.decreases x h.1).ne (congrArg T.depth h.2)

theorem step {x y : V} (ne : x ≠ y) (d : T.depth y ≤ T.depth x) :
    x ≠ T.root := by
  intro eq
  subst x
  have h : ∀ z, T.depth z ≤ T.depth T.root → z = T.root := by
    intro z
    induction z using WellFounded.induction (measure T.depth).wf with
    | h z ih =>
      intro hz
      by_cases e : z = T.root
      · exact e
      have lt := T.decreases z e
      have he := ih (T.up z) lt (le_trans lt.le hz)
      rw [he] at lt
      exact False.elim (Nat.not_lt_of_le hz lt)
  exact ne (h y d).symm

/-- A path-convex region in the internal tree. The empty region is allowed. -/
def Convex (P : V → Prop) : Prop :=
  ∀ ⦃x y⦄, P x → P y → x ≠ y → T.depth y ≤ T.depth x → P (T.up x)

def Meets (P Q : V → Prop) : Prop := ∃ v, P v ∧ Q v

def Top (P : V → Prop) (x : V) : Prop :=
  P x ∧ ∀ y, P y → T.depth x ≤ T.depth y

variable {P Q A B : V → Prop}

theorem top_exists [Fintype V] (nonempty : ∃ v, P v) : ∃ v, T.Top P v := by
  classical
  obtain ⟨v, hv⟩ := nonempty
  have hn : (Finset.univ.filter P).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨x, hx, hm⟩ := Finset.exists_min_image _ T.depth hn
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun y hy =>
    hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

/-- The deeper top of intersecting subtrees belongs to both. -/
theorem overlap [Fintype V] (p : T.Convex P) (q : T.Convex Q)
    (m : Meets P Q) (hx : T.Top P x) (hy : T.Top Q y)
    (d : T.depth x ≤ T.depth y) : P y := by
  obtain ⟨z, ⟨pz,qz⟩, low⟩ := T.top_exists (P := fun z => P z ∧ Q z) m
  by_cases e : z = y
  · exact e ▸ pz
  have dy := hy.2 _ qz
  have lt := T.decreases z (T.step e dy)
  have qu := q qz hy.1 e dy
  have zx : z ≠ x := by
    rintro rfl
    have := hy.2 _ qu
    omega
  have pu := p pz hx.1 zx (hx.2 _ pz)
  exact False.elim ((low _ ⟨pu,qu⟩).not_gt lt)

/-- Pairwise intersection of a finite nonempty family forces a common point. -/
theorem helly [Fintype V] {I : Type} [Fintype I] [Nonempty I]
    (R : I → V → Prop) (c : ∀ i, T.Convex (R i))
    (m : ∀ i j, Meets (R i) (R j)) : ∃ v, ∀ i, R i v := by
  have h (i : I) : ∃ v, T.Top (R i) v := by
    obtain ⟨v,hv,_⟩ := m i i
    exact T.top_exists ⟨v,hv⟩
  choose f hf using h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => T.depth (f i)) Finset.univ_nonempty
  exact ⟨f j, fun i => T.overlap (c i) (c j) (m i j) (hf i) (hf j)
    (hj i (Finset.mem_univ i))⟩

/-- If two connected regions both meet two disjoint connected regions,
the first two must intersect. This is the two-sided inference rule. -/
theorem bridge [Fintype V] (p : T.Convex P) (q : T.Convex Q)
    (a : T.Convex A) (b : T.Convex B) (sep : ¬ Meets A B)
    (pa : Meets P A) (pb : Meets P B) (qa : Meets Q A) (qb : Meets Q B) :
    Meets P Q := by
  obtain ⟨x,hx⟩ := T.top_exists (P := P) (by obtain ⟨v,h,_⟩ := pa; exact ⟨v,h⟩)
  obtain ⟨y,hy⟩ := T.top_exists (P := Q) (by obtain ⟨v,h,_⟩ := qa; exact ⟨v,h⟩)
  obtain ⟨u,hu⟩ := T.top_exists (P := A) (by obtain ⟨v,_,h⟩ := pa; exact ⟨v,h⟩)
  obtain ⟨v,hv⟩ := T.top_exists (P := B) (by obtain ⟨v,_,h⟩ := pb; exact ⟨v,h⟩)
  have flipM {F G : V → Prop} (h : Meets F G) : Meets G F := by
    obtain ⟨z,f,g⟩ := h
    exact ⟨z,g,f⟩
  rcases le_total (T.depth u) (T.depth v) with huv|hvu
  · have aux {F : V → Prop} {t} (f : T.Convex F) (ht : T.Top F t)
        (fa : Meets F A) (fb : Meets F B) : F v := by
      rcases le_total (T.depth t) (T.depth v) with lo|hi
      · exact T.overlap f b fb ht hv lo
      exact False.elim (sep ⟨t, T.overlap a f (flipM fa) hu ht (huv.trans hi),
        T.overlap b f (flipM fb) hv ht hi⟩)
    exact ⟨v,aux p hx pa pb,aux q hy qa qb⟩
  · have aux {F : V → Prop} {t} (f : T.Convex F) (ht : T.Top F t)
        (fa : Meets F A) (fb : Meets F B) : F u := by
      rcases le_total (T.depth t) (T.depth u) with lo|hi
      · exact T.overlap f a fa ht hu lo
      exact False.elim (sep ⟨t, T.overlap a f (flipM fa) hu ht hi,
        T.overlap b f (flipM fb) hv ht (hvu.trans hi)⟩)
    exact ⟨u,aux p hx pa pb,aux q hy qa qb⟩

end Core
end SempleSteel

/-! ## 2. Rigidity -/

namespace SempleSteel
namespace Core

variable {V W : Type}

def owner (T : Core V) (x y : V) := if T.depth y < T.depth x then x else y

theorem owner_spec (T : Core V) {x y : V} (e : T.Adj x y) :
    T.owner x y ≠ T.root ∧
    ((T.owner x y = x ∧ T.up (T.owner x y) = y) ∨
     (T.owner x y = y ∧ T.up (T.owner x y) = x)) := by
  rcases e with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [owner, if_pos (T.decreases _ h)]
    exact ⟨h, Or.inl ⟨rfl,rfl⟩⟩
  · rw [owner, if_neg (T.decreases _ h).asymm]
    exact ⟨h, Or.inr ⟨rfl,rfl⟩⟩

theorem owner_endpoints (T : Core V) {a b c d : V}
    (e : T.Adj a b) (f : T.Adj c d) (h : T.owner a b = T.owner c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have x := (T.owner_spec e).2
  have y := (T.owner_spec f).2
  rw [h] at x
  rcases x with ⟨l,r⟩|⟨l,r⟩ <;> rcases y with ⟨s,t⟩|⟨s,t⟩ <;>
    first | exact Or.inl ⟨l.symm.trans s, r.symm.trans t⟩
          | exact Or.inr ⟨l.symm.trans s, r.symm.trans t⟩
          | exact Or.inr ⟨r.symm.trans t, l.symm.trans s⟩
          | exact Or.inl ⟨r.symm.trans t, l.symm.trans s⟩

/-- Count edges by their deeper endpoints and use the root as a spare index. -/
theorem reflects [Fintype V] [Fintype W] (T : Core V) (U : Core W)
    (small : Fintype.card W ≤ Fintype.card V)
    (f : V → W) (inj : Function.Injective f)
    (pres : ∀ ⦃x y⦄, T.Adj x y → U.Adj (f x) (f y)) :
    ∀ ⦃x y⦄, U.Adj (f x) (f y) → T.Adj x y := by
  classical
  let g := fun v => if v = T.root then U.root else U.owner (f v) (f (T.up v))
  have edge (x : V) (h : x ≠ T.root) : U.Adj (f x) (f (T.up x)) :=
    pres (Or.inl ⟨h,rfl⟩)
  have gi : Function.Injective g := by
    intro x y eq
    by_cases ex : x = T.root
    · by_cases ey : y = T.root
      · exact ex.trans ey.symm
      simp only [g, if_pos ex, if_neg ey] at eq
      exact False.elim ((U.owner_spec (edge y ey)).1 eq.symm)
    by_cases ey : y = T.root
    · simp only [g, if_pos ey, if_neg ex] at eq
      exact False.elim ((U.owner_spec (edge x ex)).1 eq)
    simp only [g, if_neg ex, if_neg ey] at eq
    rcases U.owner_endpoints (edge x ex) (edge y ey) eq with h | h
    · exact inj h.1
    have p := T.decreases x ex
    have q := T.decreases y ey
    rw [inj h.2] at p
    rw [← inj h.1] at q
    exact False.elim (p.asymm q)
  have gs : Function.Surjective g := by
    by_contra h
    exact (Nat.not_lt_of_le small) (Fintype.card_lt_of_injective_not_surjective g gi h)
  intro x y adj
  obtain ⟨z,hz⟩ := gs (U.owner (f x) (f y))
  by_cases e : z = T.root
  · simp only [g, if_pos e] at hz
    exact False.elim ((U.owner_spec adj).1 hz.symm)
  simp only [g, if_neg e] at hz
  rcases U.owner_endpoints adj (edge z e) hz.symm with h|h
  · rw [inj h.1,inj h.2]
    exact Or.inl ⟨e,rfl⟩
  rw [inj h.1,inj h.2]
  exact Or.inr ⟨e,rfl⟩

end Core
end SempleSteel

/-! ## 3. Uniqueness -/

namespace SempleSteel
open Core

namespace Core
variable {V : Type} (T : Core V) {P : V → Prop}

/-- If a convex set induces a matching, it is empty, a singleton, or an edge. -/
theorem matching (cv : T.Convex P)
    (localOne : ∀ x y z, P x → P y → P z → T.Adj x y → T.Adj x z → y = z)
    {x y : V} (hx : P x) (hy : P y) (ne : x ≠ y) : T.Adj x y := by
  suffices aux : ∀ n a b, T.depth a + T.depth b < n → P a → P b → a ≠ b → T.Adj a b from
    aux (T.depth x + T.depth y + 1) x y (by omega) hx hy ne
  intro n
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    have descend (a b : V) (lt : T.depth a + T.depth b < n+1)
        (p : P a) (q : P b) (ab : a ≠ b) (d : T.depth b ≤ T.depth a) : T.Adj a b := by
      have e := T.step ab d
      have h : T.Adj a (T.up a) := Or.inl ⟨e,rfl⟩
      by_cases r : T.up a = b
      · exact r ▸ h
      have dec := T.decreases a e
      have u := cv p q ab d
      have g := ih (T.up a) b (by omega) u q r
      exact False.elim (ab (localOne _ _ _ u p q (T.flip h) g))
    intro a b lt p q ab
    rcases le_total (T.depth b) (T.depth a) with d | d
    · exact descend a b lt p q ab d
    exact T.flip (descend b a (by omega) q p ab.symm d)

/-- An exact two-point convex set is an edge. -/
theorem two (cv : T.Convex P) {x y : V} (hx : P x) (hy : P y)
    (ne : x ≠ y) (only : ∀ z, P z → z = x ∨ z = y) : T.Adj x y := by
  apply T.matching cv _ hx hy ne
  intro a b c pa pb pc ab ac
  have n1 := T.ne_of_adj ab
  have n2 := T.ne_of_adj ac
  rcases only _ pa with h|h <;> rcases only _ pb with i|i <;>
    rcases only _ pc with j|j <;> simp_all

end Core

/-- A family of state labels on the internal vertices. A proper edge colouring
arises when adjacent vertices change just one state and incident edges
change different coordinates. Regions may be empty for unused states. -/
structure Cuts {V : Type} (T : Core V) (C S : Type) where
  value : V → C → S
  convex : ∀ i s, T.Convex (fun x => value x i = s)
  change : ∀ ⦃x y⦄, T.Adj x y → ∃ a, value x a ≠ value y a ∧
    ∀ i, i ≠ a → value x i = value y i
  proper : ∀ ⦃x y z⦄ (i : C), T.Adj x y → T.Adj x z →
    value x i ≠ value y i → value x i ≠ value z i → y = z

/-- Disjoint connected regions containing the leaf attachments. Only used
for characters with no singleton leaf blocks. -/
structure Regions {W : Type} (U : Core W) (C S : Type) where
  has : C → S → W → Prop
  convex : ∀ i s, U.Convex (has i s)
  unique : ∀ ⦃i s t w⦄, has i s w → has i t w → s = t

variable {X V W C S : Type} {T : Core V} {U : Core W}
    (D : Cuts T C S) (R : Regions U C S)

def Fact (x : V) (i j : C) : Prop :=
  Meets (R.has i (D.value x i)) (R.has j (D.value x j))

def Full (x : V) := ∀ i j, Fact D R x i j

def Respects (tip : X → V) (tip' : X → W) :=
  ∀ l i, R.has i (D.value (tip l) i) (tip' l)

def SameTree (T : Core V) (U : Core W) (tip : X → V) (tip' : X → W) : Prop :=
  ∃ f : V ≃ W, (∀ x y, T.Adj x y ↔ U.Adj (f x) (f y)) ∧ ∀ l, f (tip l) = tip' l

theorem full_at_tip {tip : X → V} {tip' : X → W}
    (h : Respects D R tip tip') (l : X) : Full D R (tip l) :=
  fun i j => ⟨tip' l, h l i, h l j⟩

theorem transfer {x y : V} {i j : C}
    (hi : D.value x i = D.value y i) (hj : D.value x j = D.value y j) :
    Fact D R x i j ↔ Fact D R y i j := by
  unfold Fact
  rw [hi, hj]

theorem inferPair [Fintype W] {x y : V} {a i j : C}
    (change : D.value x a ≠ D.value y a)
    (hi : D.value x i = D.value y i) (hj : D.value x j = D.value y j)
    (xi : Fact D R x a i) (xj : Fact D R x a j)
    (yi : Fact D R y a i) (yj : Fact D R y a j) : Fact D R x i j := by
  unfold Fact at *
  rw [← hi] at yi
  rw [← hj] at yj
  have swap {P Q : W → Prop} (h : Meets P Q) : Meets Q P := by
    obtain ⟨w,p,q⟩ := h
    exact ⟨w,q,p⟩
  exact U.bridge (R.convex i _) (R.convex j _) (R.convex a _) (R.convex a _)
    (fun ⟨_,l,r⟩ => change (R.unique l r)) (swap xi) (swap yi) (swap xj) (swap yj)

namespace Cuts

theorem separates {x y : V} (h : ∀ i, D.value x i = D.value y i) : x = y := by
  by_contra ne
  have aux {x y : V} (n : x ≠ y) (d : T.depth y ≤ T.depth x)
      (eq : ∀ i, D.value x i = D.value y i) : False := by
    obtain ⟨a,ha,_⟩ := D.change (x := x) (y := T.up x) (Or.inl ⟨T.step n d,rfl⟩)
    exact ha (D.convex a (D.value x a) rfl (eq a).symm n d).symm
  rcases le_total (T.depth y) (T.depth x) with d|d
  · exact aux ne d h
  exact aux (Ne.symm ne) d (fun i => (h i).symm)

theorem fibre {x y : V} (a : C) (ne : x ≠ y)
    (same : ∀ i, i ≠ a → D.value x i = D.value y i) :
    T.Adj x y ∧ D.value x a ≠ D.value y a := by
  let P := fun z => ∀ i, i ≠ a → D.value x i = D.value z i
  have cv : T.Convex P := by
    intro v w pv pw n d i ia
    exact (D.convex i _ (pv i ia).symm (pw i ia).symm n d).symm
  have diff {v w : V} (pv : P v) (pw : P w) (h : v ≠ w) :
      D.value v a ≠ D.value w a := by
    intro eq
    apply h
    apply D.separates
    intro i
    by_cases e : i = a
    · exact e.symm ▸ eq
    exact (pv i e).symm.trans (pw i e)
  have p : P x := fun _ _ => rfl
  exact ⟨T.matching cv (fun _ _ _ u v w hv hw =>
    D.proper a hv hw (diff u v (T.ne_of_adj hv)) (diff u w (T.ne_of_adj hw)))
    p same ne, diff p same ne⟩

end Cuts

/-- Full bags force uniqueness. The target uses at least as many internal
vertices as the competitor. No binary assumption is made on the competitor. -/
theorem full_unique [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
    (tip : X → V) (tip' : X → W) (h : Respects D R tip tip')
    (small : Fintype.card W ≤ Fintype.card V) (full : ∀ x, Full D R x) :
    SameTree T U tip tip' := by
  have marks (x : V) : ∃ w, ∀ i, R.has i (D.value x i) w :=
    U.helly _ (fun i => R.convex i _) (full x)
  choose f hf using marks
  have inj : Function.Injective f := by
    intro x y eq
    exact D.separates (fun i => R.unique (eq ▸ hf x i : R.has i (D.value x i) (f y)) (hf y i))
  have onto : Function.Surjective f := by
    by_contra no
    exact small.not_gt (Fintype.card_lt_of_injective_not_surjective _ inj no)
  have preserve : ∀ ⦃x y⦄, T.Adj x y → U.Adj (f x) (f y) := by
    intro x y adj
    obtain ⟨a,ha,agree⟩ := D.change adj
    let P := fun w => ∀ i, i ≠ a → R.has i (D.value x i) w
    have cv : U.Convex P := by
      intro u v hu hv n d i ia
      exact R.convex _ _ (hu i ia) (hv i ia) n d
    have px : P (f x) := fun i _ => hf x i
    have py : P (f y) := fun i e => (agree i e).symm ▸ hf y i
    apply U.two cv px py (fun e => T.ne_of_adj adj (inj e))
    intro w hw
    obtain ⟨z,rfl⟩ := onto w
    by_cases eq : x = z
    · exact Or.inl (congrArg f eq.symm)
    have other := D.fibre a eq (fun i ia => R.unique (hw i ia) (hf z i))
    exact Or.inr (congrArg f (D.proper a other.1 adj other.2 ha))
  refine ⟨Equiv.ofBijective f ⟨inj,onto⟩, fun x y =>
    ⟨fun e => preserve e, fun e => T.reflects U small f inj preserve e⟩, ?_⟩
  intro l
  obtain ⟨z,hz⟩ := onto (tip' l)
  have eq : tip l = z := D.separates (fun i =>
    R.unique (h l i) (hz ▸ hf z i : R.has i (D.value z i) (tip' l)))
  exact (congrArg f eq).trans hz

end SempleSteel

/-! ## 4. Counting -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section

namespace Core
variable {V X : Type} (T : Core V)

def inside (A : Finset V) := A.filter (fun x => x ≠ T.root ∧ T.up x ∈ A)

theorem incidence (A : Finset V) :
    ∑ x ∈ A, (A.filter (T.Adj x)).card = 2 * (T.inside A).card := by
  let d := fun x y => if x ≠ T.root ∧ T.up x = y then 1 else 0
  have split (x y : V) : (if T.Adj x y then 1 else 0) = d x y + d y x := by
    unfold d Adj
    split_ifs with h h₁ h₂ h₃ h₄ h₅ <;> try first | rfl | tauto
    all_goals
      have l := T.decreases x h₁.1
      have r := T.decreases y h₂.1
      rw [h₁.2] at l
      rw [h₂.2] at r
      omega
  have row (x : V) :
      ∑ y ∈ A, d x y = if x ≠ T.root ∧ T.up x ∈ A then 1 else 0 := by
    by_cases e : x = T.root
    · simp [d,e]
    simp only [d,e,ne_eq,not_false_eq_true,true_and]
    exact sum_ite_eq A (T.up x) (fun _ => (1:ℕ))
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A, if T.Adj x y then (1:ℕ) else 0 := by
          simp only [sum_boole, Nat.cast_id]
    _ = ∑ x ∈ A, ∑ y ∈ A, (d x y + d y x) := by simp only [split]
    _ = (∑ x ∈ A, ∑ y ∈ A, d x y) + ∑ y ∈ A, ∑ x ∈ A, d x y := by
          simp only [sum_add_distrib]
    _ = _ := by
      rw [sum_comm (f := fun y x => d x y)]
      simp only [row, sum_boole, Nat.cast_id, inside, two_mul]

theorem inside_lt (A : Finset V) (ne : A.Nonempty) :
    (T.inside A).card < A.card := by
  obtain ⟨v,hv,lo⟩ := exists_min_image A T.depth ne
  apply card_lt_card
  refine ⟨filter_subset _ _, fun le => ?_⟩
  obtain ⟨_,nr,hu⟩ := mem_filter.mp (le hv)
  exact (lo _ hu).not_gt (T.decreases _ nr)

variable [Fintype X] [Fintype V]

def degree (tip : X → V) (v : V) :=
  (univ.filter (fun l => tip l = v)).card + (univ.filter (T.Adj v)).card

def Phylo (tip : X → V) : Prop := ∀ v, 3 ≤ T.degree tip v
def Binary (tip : X → V) : Prop := ∀ v, T.degree tip v = 3

theorem degree_sum (tip : X → V) :
    (∑ v, T.degree tip v) + 2 = Fintype.card X + 2 * Fintype.card V := by
  have e : T.inside univ = univ.erase T.root := by
    ext x
    simp [inside]
  simp only [degree, sum_add_distrib, T.incidence, e]
  rw [sum_card_fiberwise_eq_card_filter univ univ tip]
  simp only [mem_univ, filter_true, card_univ]
  have t := card_erase_add_one (mem_univ T.root)
  rw [card_univ] at t
  omega

theorem phylo_size {tip : X → V} (h : T.Phylo tip) :
    Fintype.card V + 2 ≤ Fintype.card X := by
  have a := T.degree_sum tip
  have b : ∑ _v : V, (3:ℕ) ≤ ∑ v, T.degree tip v :=
    sum_le_sum (fun v _ => h v)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b
  omega

theorem binary_size {tip : X → V} (h : T.Binary tip) :
    Fintype.card V + 2 = Fintype.card X := by
  have a := T.degree_sum tip
  simp only [show ∀ v, T.degree tip v = 3 from h, sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at a
  omega

end Core
end
end SempleSteel

/-! ## 5. Characters -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
variable {X V W C S : Type} {T : Core V} {U : Core W}

/-- A state that occurs at least twice must contain the internal neighbours
of its leaves in its spanning subtree. A singleton uses only its own leaf. -/
def Repeated (χ : X → C → S) (i : C) (s : S) :=
  ∃ l m, l ≠ m ∧ χ l i = s ∧ χ m i = s

/-- Convex characters, using disjoint connected extensions on the internal core.
Empty states and singleton blocks need no internal vertices. -/
def Displays (T : Core V) (tip : X → V) (χ : X → C → S) : Prop :=
  ∃ R : Regions T C S, ∀ l i, Repeated χ i (χ l i) → R.has i (χ l i) (tip l)

/-- Label-preserving uniqueness against every finite competitor of minimum
internal degree three, whose internal root is immaterial. -/
def Defines (T : Core V) (tip : X → V) (χ : X → C → S) [Fintype X] : Prop :=
  Displays T tip χ ∧ ∀ (W : Type) [Fintype W] (U : Core W) (tip' : X → W),
    U.Phylo tip' → Displays U tip' χ → SameTree T U tip tip'

namespace Cuts
variable (D : Cuts T C S) (tip : X → V)

def chars (l : X) : C → S := D.value (tip l)

theorem displays : Displays T tip (D.chars tip) := by
  let R : Regions T C S :=
    { has := fun i s v => D.value v i = s
      convex := D.convex
      unique := fun _ _ _ _ h g => h.symm.trans g }
  exact ⟨R,fun _ _ _ => rfl⟩

variable [Fintype X] [Fintype V]

/-- Restrict the degree sum to a single state. At most one edge leaves the
state at any vertex by properness, and a nonempty induced forest with m
vertices has fewer than m edges. -/
theorem state_size (binary : T.Binary tip) (v : V) (i : C) :
    2 ≤ (univ.filter (fun l => D.chars tip l i = D.value v i)).card := by
  let A := univ.filter (fun w => D.value w i = D.value v i)
  have nonempty : A.Nonempty := ⟨v,by simp [A]⟩
  have localBound (x : V) (hx : x ∈ A) :
      2 ≤ (univ.filter (fun l => tip l = x)).card + (A.filter (T.Adj x)).card := by
    let N := univ.filter (T.Adj x)
    have one : (N.filter (fun y => y ∉ A)).card ≤ 1 := by
      rw [card_le_one]
      intro y hy z hz
      obtain ⟨hy,ny⟩ := mem_filter.mp hy
      obtain ⟨hz,nz⟩ := mem_filter.mp hz
      have eq := (mem_filter.mp hx).2
      apply D.proper i (mem_filter.mp hy).2 (mem_filter.mp hz).2
      · intro e
        exact ny (mem_filter.mpr ⟨mem_univ _, e.symm.trans eq⟩)
      · intro e
        exact nz (mem_filter.mpr ⟨mem_univ _, e.symm.trans eq⟩)
    have same : N.filter (· ∈ A) = A.filter (T.Adj x) := by
      ext w
      simp [N, and_comm]
    have sum := card_filter_add_card_filter_not (s := N) (fun y => y ∈ A)
    rw [same] at sum
    have deg : (univ.filter (fun l => tip l = x)).card + N.card = 3 := binary x
    omega
  have h := sum_le_sum localBound
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter univ A tip,
      T.incidence, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have bound := T.inside_lt A nonempty
  have eq : univ.filter (fun l => tip l ∈ A) =
      univ.filter (fun l => D.chars tip l i = D.value v i) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, A]
    rfl
  rw [eq] at h
  omega

theorem repeated (binary : T.Binary tip) (l : X) (i : C) :
    Repeated (D.chars tip) i (D.chars tip l i) := by
  have h := D.state_size tip binary (tip l) i
  by_contra no
  have few : (univ.filter (fun m => D.chars tip m i = D.value (tip l) i)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra ne
    exact no ⟨a,b,ne,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  omega

/-- Reconstruction reduces to propagating intersections. No extra assumption
on state sizes or the number of vertices of a competing tree is needed. -/
theorem defines_of_full [Fintype C] [Nonempty C] (binary : T.Binary tip)
    (propagate : ∀ (W : Type) [Fintype W] (U : Core W) (tip' : X → W)
      (R : Regions U C S), Respects D R tip tip' → ∀ v, Full D R v) :
    Defines T tip (D.chars tip) := by
  refine ⟨D.displays tip, ?_⟩
  intro W inst U tip' phy displayed
  obtain ⟨R,valid⟩ := displayed
  have respects : Respects D R tip tip' :=
    fun l i => valid l i (D.repeated tip binary l i)
  have bound := U.phylo_size phy
  have count := T.binary_size binary
  exact full_unique D R tip tip' respects (by omega) (propagate W U tip' R respects)

end Cuts
end
end SempleSteel

/-! ## 6. Colour -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core

variable {V C X : Type} (T : Core V) (c : V → C)

/-- The index of an internal edge is its endpoint further from the root.
The colour c(root) is ignored. -/
def Proper : Prop := ∀ ⦃x y z : V⦄, T.Adj x y → T.Adj x z →
  c (T.owner x y) = c (T.owner x z) → y = z

/-- The component identifier after deleting colour i is the uppermost
vertex reachable without crossing such an edge. -/
def tag (v : V) (i : C) : V :=
  if _e : v = T.root then v
  else if c v = i then v else tag (T.up v) i
termination_by T.depth v
decreasing_by exact T.decreases v _e

theorem tag_bounds (i : C) (v : V) :
    (T.tag c v i = v ∨ T.depth (T.tag c v i) < T.depth v) ∧
    (T.tag c v i = T.root ∨ c (T.tag c v i) = i) := by
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    rw [tag]
    split
    · exact ⟨Or.inl rfl,Or.inl ‹_›⟩
    next ne =>
      split
      · exact ⟨Or.inl rfl,Or.inr ‹_›⟩
      have d := T.decreases v ne
      obtain ⟨e | e, eq⟩ := ih _ d
      · exact ⟨Or.inr (by rw [e]; exact d),eq⟩
      exact ⟨Or.inr (e.trans d),eq⟩

theorem tag_le (i : C) (v : V) : T.depth (T.tag c v i) ≤ T.depth v := by
  rcases (T.tag_bounds c i v).1 with e|e
  · exact le_of_eq (congrArg T.depth e)
  exact e.le

theorem tag_convex (i : C) (s : V) :
    T.Convex (fun v => T.tag c v i = s) := by
  intro x y hx hy ne d
  have e : T.tag c x i ≠ x := by
    intro bad
    have r : T.tag c y i = x := hy.trans (hx.symm.trans bad)
    rcases (T.tag_bounds c i y).1 with a|a
    · exact ne (r.symm.trans a)
    rw [r] at a
    exact a.not_ge d
  have n := T.step ne d
  rw [tag, dif_neg n] at e hx
  split at hx
  · rename_i h
    exact False.elim (e (if_pos h))
  exact hx

theorem owner_child {x : V} (nr : x ≠ T.root) :
    T.owner x (T.up x) = x := if_pos (T.decreases x nr)

theorem tag_edge {x y : V} (h : T.Adj x y) (i : C) :
    T.tag c x i ≠ T.tag c y i ↔ c (T.owner x y) = i := by
  have aux (v : V) (nr : v ≠ T.root) :
      T.tag c v i ≠ T.tag c (T.up v) i ↔ c v = i := by
    rw [tag, dif_neg nr]
    split
    next e =>
      refine iff_of_true ?_ e
      intro eq
      have l := T.tag_le c i (T.up v)
      rw [← eq] at l
      exact (T.decreases _ nr).not_ge l
    next e => exact iff_of_false (fun h => h rfl) e
  rcases h with ⟨nr,rfl⟩ | ⟨nr,rfl⟩
  · rw [T.owner_child nr]
    exact aux x nr
  rw [owner, if_neg (T.decreases _ nr).asymm, ne_comm]
  exact aux y nr

def cuts (h : T.Proper c) : Cuts T C V where
  value := T.tag c
  convex := T.tag_convex c
  change := by
    intro x y adj
    refine ⟨c (T.owner x y), (T.tag_edge c adj _).2 rfl, ?_⟩
    intro i ne
    by_contra bad
    exact ne ((T.tag_edge c adj _).1 bad).symm
  proper := by
    intro x y z i a b ha hb
    exact h a b (((T.tag_edge c a i).1 ha).trans ((T.tag_edge c b i).1 hb).symm)

variable [Fintype V] [Fintype X]

def edgesOf (i : C) : Finset V := (univ.erase T.root).filter (fun v => c v = i)
def load (i : C) : ℕ := (T.edgesOf c i).card

theorem state_bound (h : T.Proper c) (tip : X → V) (i : C) :
    (univ.image (fun l => (T.cuts c h).chars tip l i)).card ≤ T.load c i + 1 := by
  have sub : univ.image (fun l => (T.cuts c h).chars tip l i) ⊆
      insert T.root (T.edgesOf c i) := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    change T.tag c (tip l) i ∈ insert T.root (T.edgesOf c i)
    by_cases e : T.tag c (tip l) i = T.root
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr
      ⟨mem_erase.mpr ⟨e,mem_univ _⟩,(T.tag_bounds c i (tip l)).2.resolve_left e⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem total [Fintype C] : (∑ i, T.load c i) + 1 = Fintype.card V := by
  unfold load edgesOf
  rw [sum_card_fiberwise_eq_card_filter _ _ c]
  simp only [mem_univ,filter_true]
  exact card_erase_add_one (mem_univ _)

def Equitable : Prop := ∀ i j, T.load c i ≤ T.load c j + 1

theorem load_bound [Fintype C] {r : ℕ} (pos : 0 < r) (h : T.Equitable c)
    (size : Fintype.card V ≤ Fintype.card C * (r-1) + 1) (i : C) :
    T.load c i + 1 ≤ r := by
  by_contra bad
  have lo (j : C) (_ : j ∈ (univ : Finset C)) : r-1 ≤ T.load c j := by
    have := h i j
    omega
  have hi : (∑ _j : C, (r-1)) < ∑ j, T.load c j := by
    apply sum_lt_sum lo
    exact ⟨i,mem_univ _,by omega⟩
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hi
  have t := T.total c
  omega

end Core
end
end SempleSteel

/-! ## 7. Propagation -/

namespace SempleSteel
open Finset
open scoped Classical

namespace Core
variable {X V C : Type} (T : Core V) (c : V → C)

def Child (x y : V) : Prop := y ≠ T.root ∧ T.up y = x

def Clean : Prop :=
  ∀ ⦃x y z w⦄, T.Child x y → T.Child x z → y ≠ z → T.Child y w → c w ≠ c z

def Out (v : V) (i : C) : Prop := ∃ y, T.Child v y ∧ c y = i

theorem owner_down {x y : V} (h : T.Child x y) : T.owner x y = y := by
  obtain ⟨nr,rfl⟩ := h
  exact if_neg (T.decreases _ nr).asymm

theorem child_adj {x y : V} (h : T.Child x y) : T.Adj x y := Or.inr h

theorem child_step {x y : V} (h : T.Child x y) : T.depth x < T.depth y := by
  rw [← h.2]
  exact T.decreases _ h.1

theorem no_repeat (pr : T.Proper c) {x : V} (nx : x ≠ T.root) :
    ¬T.Out c x (c x) := by
  rintro ⟨y,h,eq⟩
  have ey := T.child_adj h
  have ep : T.Adj x (T.up x) := Or.inl ⟨nx,rfl⟩
  have z := pr ey ep (by rw [T.owner_down h, T.owner_child nx, eq])
  have d := T.child_step h
  rw [z] at d
  exact (T.decreases x nx).asymm d

theorem sibling_free (cl : T.Clean c) {x y z : V}
    (hy : T.Child x y) (hz : T.Child x z) (ne : c y ≠ c z) :
    ¬T.Out c y (c z) := by
  rintro ⟨w,hw,e⟩
  exact cl hy hz (fun r => ne (congrArg c r)) hw e

variable [Fintype V] [Fintype X]

/-- With no attached leaf there are at least two child edges, or three
at the internal root. The forbidden colours need not be present. -/
theorem pick {tip : X → V} (binary : T.Binary tip) (pr : T.Proper c)
    {x : V} (none : ¬∃ l, tip l = x)
    (blocked : Finset C) (size : blocked.card ≤ 1 ∨
      (x = T.root ∧ blocked.card ≤ 2)) :
    ∃ y, T.Child x y ∧ c y ∉ blocked := by
  let N := univ.filter (T.Adj x)
  let B := if x = T.root then blocked else insert (c x) blocked
  have small : B.card ≤ 2 := by
    unfold B
    have le := card_insert_le (c x) blocked
    split <;> rcases size with h|⟨h,g⟩ <;> first | omega | contradiction
  have empty : univ.filter (fun l => tip l = x) = ∅ := by
    ext l
    simp [show tip l ≠ x from fun e => none ⟨l,e⟩]
  have deg := binary x
  unfold degree at deg
  rw [empty,card_empty,zero_add] at deg
  change N.card = 3 at deg
  by_contra bad
  have le : N.card ≤ B.card := by
    apply card_le_card_of_injOn (fun y => c (T.owner x y))
    · intro y hy
      have adj := (mem_filter.mp hy).2
      rcases adj with ⟨nr,e⟩|h
      · subst y
        change c (T.owner x (T.up x)) ∈ B
        simp [B,nr,T.owner_child nr]
      have child : T.Child x y := h
      have inside : c y ∈ blocked := by
        by_contra no
        exact bad ⟨y,child,no⟩
      change c (T.owner x y) ∈ B
      rw [T.owner_down child]
      unfold B
      split
      · exact inside
      exact mem_insert_of_mem inside
    · intro y hy z hz e
      exact pr (mem_filter.mp hy).2 (mem_filter.mp hz).2 e
  omega

theorem below (P : V → Prop)
    (step : ∀ v, (∀ y, T.Child v y → P y) → P v) : ∀ x, P x := by
  let rank : V → ℕ := fun x => (univ.filter (fun y => T.depth x < T.depth y)).card
  have lt (x y : V) (h : T.Child x y) : rank y < rank x := by
    have d := T.child_step h
    apply card_lt_card
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,d.trans (mem_filter.mp hz).2⟩
    intro e
    exact (Nat.lt_irrefl _) (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ y,d⟩))).2
  intro x
  induction x using WellFounded.induction (measure rank).wf with
  | h x ih => exact step x fun y hy => ih y (lt x y hy)

end Core
end SempleSteel

/-! ## 8. Clean -/

namespace SempleSteel
open Finset
open scoped Classical
namespace Core
variable {X V W C : Type} {T : Core V} {U : Core W} {c : V → C}
    (pr : T.Proper c) (R : Regions U C V)
    {tip : X → V} {tip' : X → W}

theorem across {v y : V} (h : T.Child v y) {i : C} (ne : i ≠ c y) :
    (T.cuts c pr).value v i = (T.cuts c pr).value y i := by
  by_contra no
  have e := (T.tag_edge c (T.child_adj h) i).1 no
  rw [T.owner_down h] at e
  exact ne e.symm

theorem from_child {v y : V} (h : T.Child v y) {i j : C}
    (ni : i ≠ c y) (nj : j ≠ c y)
    (p : Fact (T.cuts c pr) R y i j) : Fact (T.cuts c pr) R v i j :=
  (transfer _ R (across pr h ni) (across pr h nj)).mpr p

theorem down_change {v y : V} (h : T.Child v y) :
    (T.cuts c pr).value v (c y) ≠ (T.cuts c pr).value y (c y) :=
  (T.tag_edge c (T.child_adj h) _).2 (congrArg c (T.owner_down h))

variable [Fintype X] [Fintype V] [Fintype W]

/-- First pass. Only a pair of child colours can be absent, and even
that exception vanishes at the root. -/
theorem upward (binary : T.Binary tip) (cl : T.Clean c)
    (h : Respects (T.cuts c pr) R tip tip') :
    ∀ v i j, (v = T.root ∨ ¬(T.Out c v i ∧ T.Out c v j)) →
      Fact (T.cuts c pr) R v i j := by
  apply T.below
  intro v ih
  by_cases atLeaf : ∃ l, tip l = v
  · obtain ⟨l,rfl⟩ := atLeaf
    exact fun i j _ => full_at_tip _ _ h l i j
  have one (y : V) (hy : T.Child v y) (i : C)
      (ok : v = T.root ∨ ¬ T.Out c v i) :
      Fact (T.cuts c pr) R v (c y) i := by
    obtain ⟨z,hz,avoid⟩ : ∃ z, T.Child v z ∧ c z ∉ ({c y,i} : Finset C) := by
      rcases ok with rfl | out
      · apply T.pick c binary pr atLeaf
        right
        exact ⟨rfl, (card_insert_le _ _).trans (by simp)⟩
      obtain ⟨z,hz,hc⟩ := T.pick c binary pr atLeaf {c y} (Or.inl (by simp))
      refine ⟨z,hz,?_⟩
      simp only [mem_insert,mem_singleton]
      exact fun e => e.elim (fun p => hc (mem_singleton.mpr p)) (fun p => out ⟨_,hz,p⟩)
    simp only [mem_insert,mem_singleton,not_or] at avoid
    exact from_child pr R hz (Ne.symm avoid.1) (Ne.symm avoid.2)
      (ih z hz (c y) i (Or.inr fun q => T.sibling_free c cl hz hy avoid.1 q.1))
  intro i j condition
  by_cases oi : T.Out c v i
  · obtain ⟨y,hy,rfl⟩ := oi
    exact one y hy j (condition.imp_right (fun f b => f ⟨⟨_,hy,rfl⟩,b⟩))
  by_cases oj : T.Out c v j
  · obtain ⟨y,hy,rfl⟩ := oj
    obtain ⟨w,p,q⟩ := one y hy i (Or.inr oi)
    exact ⟨w,q,p⟩
  obtain ⟨y,hy,_⟩ := T.pick c binary pr atLeaf ∅ (Or.inl (by simp))
  have ni : i ≠ c y := fun e => oi ⟨_,hy,e.symm⟩
  have nj : j ≠ c y := fun e => oj ⟨_,hy,e.symm⟩
  have avail (b : C) := ih y hy (c y) b
    (Or.inr (fun q => T.no_repeat c pr hy.1 q.1))
  exact inferPair _ R (down_change pr hy) (across pr hy ni) (across pr hy nj)
    (one y hy i (Or.inr oi)) (one y hy j (Or.inr oj)) (avail i) (avail j)

/-- Second pass. Both child colours differ from the stem, so any
remaining pair is shared with the already complete parent. -/
theorem fill (binary : T.Binary tip) (cl : T.Clean c)
    (h : Respects (T.cuts c pr) R tip tip') :
    ∀ v, Full (T.cuts c pr) R v := by
  have bottom := upward pr R binary cl h
  intro v
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    intro i j
    by_cases root : v = T.root
    · exact bottom v i j (Or.inl root)
    by_cases both : T.Out c v i ∧ T.Out c v j
    · have rare := T.no_repeat c pr root
      have ni : i ≠ c v := fun e => rare (e ▸ both.1)
      have nj : j ≠ c v := fun e => rare (e ▸ both.2)
      have child : T.Child (T.up v) v := ⟨root,rfl⟩
      exact (transfer _ R (across pr child ni) (across pr child nj)).mp
        (ih (T.up v) (T.decreases v root) i j)
    exact bottom v i j (Or.inr both)

theorem clean_defines [Fintype C] [Nonempty C]
    (binary : T.Binary tip) (cl : T.Clean c) :
    Defines T tip ((T.cuts c pr).chars tip) := by
  apply Cuts.defines_of_full _ _ binary
  intro W inst U tip' R h
  exact fill pr R binary cl h

end Core
end SempleSteel

/-! ## 9. Packing -/

/-! A bounded-capacity packing lemma for a symmetric conflict relation.
No external graph colouring theorem is used. -/
namespace SempleSteel.Packing
open Finset
open scoped Classical
noncomputable section

variable {V C : Type} (N : V → Finset V) (q : ℕ)

def bucket (s : Finset V) (f : V → C) (i : C) : Finset V := s.filter (fun x => f x = i)

def Good (s : Finset V) (f : V → C) : Prop :=
  (∀ i, (bucket s f i).card ≤ q) ∧
  ∀ x ∈ s, ∀ y ∈ s, y ∈ N x → f x ≠ f y

variable (sym : ∀ x y, y ∈ N x → x ∈ N y) (irr : ∀ x, x ∉ N x)
    {s : Finset V} {f : V → C}

include sym irr in
theorem put (ok : Good N q s f) {x : V} (new : x ∉ s) (i : C)
    (room : (bucket s f i).card < q)
    (free : ∀ y ∈ s, y ∈ N x → f y ≠ i) :
    ∃ g, Good N q (insert x s) g ∧ g x = i ∧ (∀ y ∈ s, g y = f y) ∧
      ∀ j, j ≠ i → bucket (insert x s) g j = bucket s f j := by
  let g := fun z => if z = x then i else f z
  have agree (z : V) (hz : z ∈ s) : g z = f z :=
    if_neg (fun e : z = x => new (e ▸ hz))
  have atx : g x = i := if_pos rfl
  have diff (j : C) (h : j ≠ i) : bucket (insert x s) g j = bucket s f j := by
    ext y
    simp only [bucket, mem_filter, mem_insert]
    by_cases e : y = x
    · subst y
      simp [atx,h.symm,new]
    by_cases h' : y ∈ s
    · simp [e,h',agree y h']
    simp [e,h']
  refine ⟨g, ⟨?_,?_⟩,atx,agree,diff⟩
  · intro j
    by_cases e : j = i
    · subst j
      have sub : bucket (insert x s) g i ⊆ insert x (bucket s f i) := by
        intro y hy
        obtain ⟨m,b⟩ := mem_filter.mp hy
        rcases mem_insert.mp m with eq|t
        · exact mem_insert.mpr (Or.inl eq)
        exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨t,(agree y t).symm.trans b⟩))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans room)
    rw [diff j e]
    exact ok.1 j
  · intro a ha b hb edge
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact False.elim (irr _ edge)
    · rw [atx,agree _ v]
      exact (free _ v edge).symm
    · rw [atx,agree _ u]
      exact free _ u (sym _ _ edge)
    · rw [agree _ u,agree _ v]
      exact ok.2 _ u _ v edge

theorem drop (ok : Good N q s f) (y : V) (hy : y ∈ s) :
    Good N q (s.erase y) f ∧ (bucket (s.erase y) f (f y)).card < q := by
  have sub (j : C) : bucket (s.erase y) f j ⊆ bucket s f j := by
    intro z hz
    obtain ⟨m,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp m).2,b⟩
  refine ⟨⟨fun j => (card_le_card (sub j)).trans (ok.1 j), ?_⟩,?_⟩
  · intro a ha b hb
    exact ok.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  apply lt_of_lt_of_le _ (ok.1 (f y))
  apply card_lt_card
  refine ⟨sub _, fun h => ?_⟩
  have t := h (mem_filter.mpr ⟨hy,rfl⟩)
  exact (mem_erase.mp (mem_filter.mp t).1).1 rfl

theorem slack [Fintype C] (lt : s.card < Fintype.card C * q) (f : V → C) :
    ∃ i, (bucket s f i).card < q := by
  by_contra no
  have h : (∑ _i : C, q) ≤ ∑ i, (bucket s f i).card := by
    apply sum_le_sum
    intro i _
    exact Nat.le_of_not_lt (fun bad => no ⟨i,bad⟩)
  unfold bucket at h
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
      sum_card_fiberwise_eq_card_filter _ _ f] at h
  simp only [mem_univ, filter_true] at h
  exact lt.not_ge h

include sym irr in
/-- A conflict-free class with space can take x directly. If every such
class is full, move one of its vertices to the designated slack class. -/
theorem pack [Fintype C] [Nonempty C] (degree : ∀ v, (N v).card ≤ 8)
    (many : 16 ≤ Fintype.card C) (s : Finset V)
    (capacity : s.card ≤ Fintype.card C * q) : ∃ f : V → C, Good N q s f := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨fun _ => c,by simp [Good,bucket]⟩
  | @insert x s new ih =>
    rw [card_insert_of_notMem new] at capacity
    obtain ⟨f,ok⟩ := ih (by omega)
    obtain ⟨p,space⟩ := slack q (s := s) (by omega) f
    let B := (N x).image f
    let A := univ \ B
    have free (i) (hi : i ∈ A) (z) (_ : z ∈ s) (e : z ∈ N x) : f z ≠ i :=
      fun eq => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨z,e,eq⟩)
    by_cases easy : ∃ i ∈ A, (bucket s f i).card < q
    · obtain ⟨i,hi,room⟩ := easy
      obtain ⟨g,hg,_⟩ := put N q sym irr ok new i room (free _ hi)
      exact ⟨g,hg⟩
    have forced (i) (hi : i ∈ A) : q ≤ (bucket s f i).card :=
      Nat.le_of_not_lt (fun h => easy ⟨i,hi,h⟩)
    have enough : 8 ≤ A.card := by
      have h := card_sdiff_add_card_eq_card (show B ⊆ univ from subset_univ _)
      rw [card_univ] at h
      have h' : B.card ≤ 8 := card_image_le.trans (degree x)
      unfold A
      omega
    have large : 8*q ≤ (s.filter (fun v => f v ∈ A)).card := by
      have h := sum_le_sum forced
      unfold bucket at h
      rw [sum_card_fiberwise_eq_card_filter s A f, sum_const, nsmul_eq_mul, Nat.cast_id] at h
      exact (Nat.mul_le_mul_right _ enough).trans h
    have small := card_biUnion_le_card_mul (bucket s f p) N 8 (fun v _ => degree v)
    obtain ⟨y,hy,out⟩ : ∃ y ∈ s.filter (fun v => f v ∈ A),
        y ∉ (bucket s f p).biUnion N := by
      by_contra no
      have sub : s.filter (fun v => f v ∈ A) ⊆ (bucket s f p).biUnion N := by
        intro y hy
        by_contra outside
        exact no ⟨y,hy,outside⟩
      have h := card_le_card sub
      omega
    obtain ⟨ys,allowed⟩ := mem_filter.mp hy
    have different : f y ≠ p := by
      intro e
      have full := forced _ allowed
      rw [e] at full
      omega
    obtain ⟨ok',room⟩ := drop N q ok y ys
    have sub : bucket (s.erase y) f p ⊆ bucket s f p := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
    have fresh : ∀ z ∈ s.erase y, z ∈ N y → f z ≠ p := by
      intro z hz e eq
      exact out (mem_biUnion.mpr
        ⟨z,mem_filter.mpr ⟨(mem_erase.mp hz).2,eq⟩,sym _ _ e⟩)
    obtain ⟨g,good,gy,agree,unchanged⟩ := put N q sym irr ok' (notMem_erase y s) p
      (lt_of_le_of_lt (card_le_card sub) space) fresh
    rw [insert_erase ys] at good unchanged
    have room' : (bucket s g (f y)).card < q := by rw [unchanged _ different]; exact room
    have free' : ∀ z ∈ s, z ∈ N x → g z ≠ f y := by
      intro z hz e
      by_cases h : z = y
      · rw [h,gy]; exact different.symm
      rw [agree _ (mem_erase.mpr ⟨h,hz⟩)]
      exact free _ allowed z hz e
    obtain ⟨l,valid,_⟩ := put N q sym irr good new (f y) room' free'
    exact ⟨l,valid⟩

end
end SempleSteel.Packing

/-! ## 10. Conflict -/

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section

variable {V X C : Type} [Fintype V] (T : Core V)

/-- An edge is indexed by its child vertex. Colours at a fork must be
distinct from each other and from the colours at adjacent forks. -/
def kids (x : V) := univ.filter (T.Child x)

def group (x : V) := if x = T.root then ∅ else T.kids (T.up x)

def nearby (x : V) :=
  ((T.group x ∪ T.group (T.up x)) ∪ (T.group x).biUnion T.kids).erase x

def conflict (x : V) := (T.nearby x).filter (fun y => x ∈ T.nearby y)

theorem conflict_symm (x y : V) (h : y ∈ T.conflict x) : x ∈ T.conflict y :=
  mem_filter.mpr (mem_filter.mp h).symm

theorem conflict_irrefl (x : V) : x ∉ T.conflict x :=
  fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl

theorem kids_iff {x y : V} : y ∈ T.kids x ↔ T.Child x y := by simp [kids]

theorem self_group {x : V} (nr : x ≠ T.root) : x ∈ T.group x := by
  rw [group, if_neg nr, T.kids_iff]
  exact ⟨nr,rfl⟩

theorem siblings {v x y : V} (hx : T.Child v x) (hy : T.Child v y) :
    y ∈ T.group x := by
  rw [group, if_neg hx.1, hx.2]
  exact T.kids_iff.mpr hy

theorem siblings_conflict {v x y : V} (hx : T.Child v x) (hy : T.Child v y)
    (ne : x ≠ y) : y ∈ T.conflict x := by
  have aux {a b : V} (p : T.Child v a) (q : T.Child v b) (d : a ≠ b) :
      b ∈ T.nearby a :=
    mem_erase.mpr ⟨d.symm,mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (T.siblings p q))))⟩
  exact mem_filter.mpr ⟨aux hx hy ne,aux hy hx ne.symm⟩

theorem lower_conflict {v x y z : V} (hx : T.Child v x) (hy : T.Child v y)
    (hz : T.Child y z) : z ∈ T.conflict x := by
  have ne : z ≠ x := by
    intro eq
    subst z
    have p := hx.2.symm.trans hz.2
    have lt := T.child_step hy
    rw [p] at lt
    exact lt.false
  apply mem_filter.mpr
  constructor
  · exact mem_erase.mpr ⟨ne, mem_union.mpr <| Or.inr <| mem_biUnion.mpr
      ⟨y,T.siblings hx hy,T.kids_iff.mpr hz⟩⟩
  · apply mem_erase.mpr
    refine ⟨ne.symm,mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))⟩
    rw [hz.2]
    exact T.siblings hy hx

variable [Fintype X] {tip : X → V}

theorem kids_le (binary : T.Binary tip) (x : V) : (T.kids x).card ≤ 3 := by
  have sub : T.kids x ⊆ univ.filter (T.Adj x) := by
    intro y h
    exact mem_filter.mpr ⟨mem_univ _,T.child_adj (T.kids_iff.mp h)⟩
  have b := binary x
  unfold degree at b
  have t := card_le_card sub
  omega

theorem kids_below (binary : T.Binary tip) (x : V) (nr : x ≠ T.root) :
    (T.kids x).card ≤ 2 := by
  have h : T.up x ∉ T.kids x := by
    intro bad
    exact (T.child_step (T.kids_iff.mp bad)).asymm (T.decreases _ nr)
  have sub : insert (T.up x) (T.kids x) ⊆ univ.filter (T.Adj x) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with rfl|k
    · exact Or.inl ⟨nr,rfl⟩
    exact T.child_adj (T.kids_iff.mp k)
  have b := binary x
  unfold degree at b
  have t := card_le_card sub
  rw [card_insert_of_notMem h] at t
  omega

theorem degree_eight (binary : T.Binary tip) (x : V) : (T.conflict x).card ≤ 8 := by
  apply le_trans (card_filter_le _ _)
  by_cases e : x = T.root
  · subst x
    simp [nearby,group,T.fixed]
  have down := card_biUnion_le_card_mul (T.group x) T.kids 2 (by
    intro y hy
    rw [group, if_neg e] at hy
    exact T.kids_below binary y (T.kids_iff.mp hy).1)
  have bound := card_union_le (T.group x ∪ T.group (T.up x))
    ((T.group x).biUnion T.kids)
  have above := card_union_le (T.group x) (T.group (T.up x))
  have save : (T.nearby x).card + 1 =
      ((T.group x ∪ T.group (T.up x)) ∪ (T.group x).biUnion T.kids).card :=
    card_erase_add_one (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (T.self_group e)))))
  by_cases parent : T.up x = T.root
  · have size : (T.group x).card ≤ 3 := by
      rw [group,if_neg e]; exact T.kids_le binary _
    have zero : (T.group (T.up x)).card = 0 := by simp [group,parent]
    omega
  have size : (T.group x).card ≤ 2 := by
    rw [group, if_neg e]
    exact T.kids_below binary _ parent
  have hi : (T.group (T.up x)).card ≤ 3 := by
    rw [group, if_neg parent]
    exact T.kids_le binary _
  omega

theorem compatible {c : V → C} {q : ℕ}
    (g : Packing.Good T.conflict q (univ.erase T.root) c) :
    T.Proper c ∧ T.Clean c := by
  have sep {x y : V} (hx : x ≠ T.root) (hy : y ≠ T.root)
      (e : y ∈ T.conflict x) : c x ≠ c y :=
    g.2 x (mem_erase.mpr ⟨hx,mem_univ _⟩) y (mem_erase.mpr ⟨hy,mem_univ _⟩) e
  have updown {x y : V} (nx : x ≠ T.root) (hy : T.Child x y) : c x ≠ c y :=
    sep nx hy.1 (T.lower_conflict (v := T.up x) ⟨nx,rfl⟩ ⟨nx,rfl⟩ hy)
  constructor
  · intro x y z a b eq
    rcases a with ⟨nx,rfl⟩|a <;> rcases b with ⟨nx',ez⟩|b
    · exact ez
    · rw [T.owner_child nx,T.owner_down b] at eq
      exact False.elim (updown nx b eq)
    · rw [← ez,T.owner_down a,T.owner_child nx'] at eq
      exact False.elim (updown nx' a eq.symm)
    · rw [T.owner_down a,T.owner_down b] at eq
      by_contra ne
      exact sep a.1 b.1 (T.siblings_conflict a b ne) eq
  intro v y z w hy hz _ hw
  exact (sep hz.1 hw.1 (T.lower_conflict hz hy hw)).symm

end
end SempleSteel.Core

/-! ## 11. Threshold -/

namespace SempleSteel
open Finset
open scoped Classical

/-- At most r distinct leaf values in every character. -/
def StateBound {X C S : Type} [Fintype X] (χ : X → C → S) (r : ℕ) : Prop :=
  ∀ i, (univ.image (fun l => χ l i)).card ≤ r

/-- k indexed characters suffice on the given tree. States may use arbitrary
identifiers. Only the number of different identifiers appearing on leaves counts. -/
def Attains {X V : Type} [Fintype X] (T : Core V) (tip : X → V) (r k : ℕ) : Prop :=
  ∃ (S : Type) (χ : X → Fin k → S), StateBound χ r ∧ Defines T tip χ

/-- For n ≥ 4 and r ≥ 2 this is ceil((n-3)/(r-1)). -/
def target (n r : ℕ) := (n-4)/(r-1) + 1

theorem target_iff {n r k : ℕ} (hn : 4 ≤ n) (hr : 2 ≤ r) :
    target n r ≤ k ↔ n-3 ≤ k*(r-1) := by
  have pos : 0 < r-1 := by omega
  unfold target
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul pos]
  omega

variable {X V : Type} [Fintype X] [Fintype V] (T : Core V) (tip : X → V)

/-- The unrestricted upper-bound statement. Its proof remains the goal. -/
def Upper : Prop := ∀ r : ℕ, 4 ≤ r → 3*r+1 ≤ Fintype.card X → T.Binary tip →
  Attains T tip r (target (Fintype.card X) r)

theorem large_palette (bin : T.Binary tip) {r k : ℕ} (many : 16 ≤ k)
    (capacity : Fintype.card X - 3 ≤ k*(r-1)) (hr : 2 ≤ r) :
    Attains T tip r k := by
  have : NeZero k := ⟨by omega⟩
  have size := T.binary_size bin
  have ok : (univ.erase T.root).card ≤ Fintype.card (Fin k) * (r-1) := by
    rw [Fintype.card_fin,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨c,g⟩ := Packing.pack T.conflict (r-1) T.conflict_symm T.conflict_irrefl
    (T.degree_eight bin) (by simpa using many : 16 ≤ Fintype.card (Fin k)) _ ok
  obtain ⟨pr,cl⟩ := T.compatible g
  refine ⟨V,(T.cuts c pr).chars tip,?_, Core.clean_defines pr bin cl⟩
  intro i
  have b : T.load c i ≤ r-1 := g.1 i
  exact (T.state_bound c pr tip i).trans (by omega)

/-- A uniform linear sufficient threshold. No hypothesis about a colouring,
an abstract certificate, or a particular competitor is used here. -/
theorem linear_upper (bin : T.Binary tip) {r : ℕ} (hr : 2 ≤ r)
    (hn : 15*(r-1)+4 ≤ Fintype.card X) :
    Attains T tip r (target (Fintype.card X) r) := by
  have h4 : 4 ≤ Fintype.card X := by omega
  have many : 16 ≤ target (Fintype.card X) r := by
    by_contra h
    have bad := (target_iff (k := 15) h4 hr).mp (by omega)
    omega
  exact large_palette T tip bin many ((target_iff h4 hr).mp le_rfl) hr

/-- The remaining palette sizes are finite even though the state and
leaf counts in each case are unbounded. -/
def Remaining : Prop := ∀ (r k : ℕ), 4 ≤ r → 3*r+1 ≤ Fintype.card X →
  4 ≤ k → k < 16 → target (Fintype.card X) r = k → T.Binary tip →
  Attains T tip r k

theorem upper_iff_remaining : Upper T tip ↔ Remaining T tip := by
  constructor
  · intro h r k hr hn _ _ e b
    subst k
    exact h r hr hn b
  intro h r hr hn b
  have start := target_iff (n := Fintype.card X) (r := r) (k := 3) (by omega) (by omega)
  have four : 4 ≤ target (Fintype.card X) r := by omega
  by_cases high : 15*(r-1)+4 ≤ Fintype.card X
  · exact linear_upper T tip b (by omega) high
  have last := target_iff (n := Fintype.card X) (r := r) (k := 15) (by omega) (by omega)
  exact h r _ hr hn four (by omega) rfl b

end SempleSteel

/-! ## 12. Contraction -/

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section
variable {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root)

theorem up_ne {v : V} (nr : v ≠ T.root) : T.up v ≠ v :=
  fun e => (T.decreases v nr).ne (congrArg T.depth e)

def collapse (nx : x ≠ T.root) (v : V) : {z : V // z ≠ x} :=
  if h : v = x then ⟨T.up x,T.up_ne nx⟩ else ⟨v,h⟩

theorem keep {v : V} (h : v ≠ x) : (T.collapse nx v).val = v := by
  simp [collapse,h]

theorem move : (T.collapse nx x).val = T.up x := by simp [collapse]

theorem lower (v : V) : T.depth (T.collapse nx v).val ≤ T.depth v := by
  by_cases h : v = x
  · subst v; rw [T.move nx]; exact (T.decreases x nx).le
  rw [T.keep nx h]

def contract (nx : x ≠ T.root) : Core {v : V // v ≠ x} where
  root := ⟨T.root,nx.symm⟩
  up v := T.collapse nx (T.up v.val)
  depth v := T.depth v.val
  fixed := by
    apply Subtype.ext
    exact (T.keep nx (v := T.up T.root) (by rw [T.fixed]; exact nx.symm)).trans T.fixed
  decreases v ne := by
    have h : v.val ≠ T.root := fun e => ne (Subtype.ext e)
    exact lt_of_le_of_lt (T.lower nx _) (T.decreases _ h)

theorem collapse_eq {u v : V} (e : T.collapse nx u = T.collapse nx v) :
    u = v ∨ (u = x ∧ v = T.up x) ∨ (v = x ∧ u = T.up x) := by
  have h := congrArg Subtype.val e
  by_cases hu : u = x
  · subst u
    by_cases hv : v = x
    · exact Or.inl hv.symm
    rw [T.move nx,T.keep nx hv] at h
    exact Or.inr (Or.inl ⟨rfl,h.symm⟩)
  rw [T.keep nx hu] at h
  by_cases hv : v = x
  · subst v
    rw [T.move nx] at h
    exact Or.inr (Or.inr ⟨rfl,h⟩)
  rw [T.keep nx hv] at h
  exact Or.inl h

def push (nx : x ≠ T.root) (P : V → Prop) (w : {v : V // v ≠ x}) :=
  ∃ v, P v ∧ T.collapse nx v = w

theorem push_convex {P : V → Prop} (cv : T.Convex P) :
    (T.contract nx).Convex (T.push nx P) := by
  intro v w pv pw ne less
  change T.depth w.val ≤ T.depth v.val at less
  obtain ⟨a,ha,ea⟩ := pv
  obtain ⟨b,hb,eb⟩ := pw
  have ev := congrArg Subtype.val ea
  have ew := congrArg Subtype.val eb
  have pa : P v.val := by
    by_cases ax : a = x
    · subst a
      rw [T.move nx] at ev
      rw [← ev]
      have lowerA := T.decreases x nx
      have lb : T.depth b ≤ T.depth x := by
        by_cases bx : b = x
        · rw [bx]
        rw [T.keep nx bx] at ew
        rw [ew]
        rw [ev] at lowerA
        exact less.trans lowerA.le
      exact cv ha hb (fun e => ne (ea.symm.trans ((congrArg _ e).trans eb))) lb
    rw [T.keep nx ax] at ev
    exact ev ▸ ha
  refine ⟨T.up v.val, ?_, rfl⟩
  by_cases bx : b = x
  · subst b
    by_cases order : T.depth x ≤ T.depth v.val
    · exact cv pa hb v.property order
    rw [T.move nx] at ew
    have pb : P w.val := ew ▸ cv hb pa (Ne.symm v.property) (Nat.le_of_not_ge order)
    exact cv pa pb (fun h => ne (Subtype.ext h)) less
  rw [T.keep nx bx] at ew
  exact cv pa (ew ▸ hb : P w.val) (fun h => ne (Subtype.ext h)) less

end
end SempleSteel.Core

/-! ## 13. Degree -/

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section
variable {V X : Type} (T : Core V) {x : V} (nx : x ≠ T.root)

theorem away {w : {v : V // v ≠ x}} (h : w.val ≠ T.up x) {a : V} :
    T.collapse nx a = w ↔ a = w.val := by
  constructor
  · intro e
    have z := congrArg Subtype.val e
    by_cases m : a = x
    · subst a
      rw [T.move nx] at z
      exact False.elim (h z.symm)
    rw [T.keep nx m] at z
    exact z
  intro e
  subst a
  exact Subtype.ext (T.keep nx w.property)

include nx in
theorem no_triangle {v : V} (h : v ≠ T.up x)
    (p : T.Adj v x) (q : T.Adj v (T.up x)) : False := by
  rcases p with ⟨nr,p⟩|p
  · have l := T.decreases v nr
    rw [p] at l
    rcases q with ⟨_,eq⟩|⟨r,eq⟩
    · exact T.up_ne nx (eq.symm.trans p)
    have m := T.decreases _ r
    rw [eq] at m
    have n := T.decreases _ nx
    omega
  exact h p.2.symm

variable [Fintype V] [Fintype X]
theorem away_degree (tip : X → V) (w : {v : V // v ≠ x}) (h : w.val ≠ T.up x) :
    (T.contract nx).degree (T.collapse nx ∘ tip) w = T.degree tip w.val := by
  unfold degree
  refine congrArg₂ Nat.add (congrArg Finset.card ?_) ?_
  · ext l
    simp only [mem_filter,Function.comp_apply,T.away nx h]
  symm
  apply card_bij (fun v _ => T.collapse nx v)
  · intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hv).2 with ⟨nr,p⟩|⟨nr,p⟩
    · exact Or.inl ⟨fun e => nr (congrArg Subtype.val e),congrArg (T.collapse nx) p⟩
    have vx : v ≠ x := fun e => h (p.symm.trans (congrArg T.up e))
    have k := T.keep nx vx
    right
    constructor
    · intro e
      exact nr (k.symm.trans (congrArg Subtype.val e))
    change T.collapse nx (T.up (T.collapse nx v).val) = w
    rw [k,p]
    exact Subtype.ext (T.keep nx w.property)
  · intro a ha b hb eq
    have u := (mem_filter.mp ha).2
    have v := (mem_filter.mp hb).2
    rcases T.collapse_eq nx eq with r|⟨e,f⟩|⟨e,f⟩
    · exact r
    · rw [e] at u
      rw [f] at v
      exact False.elim (T.no_triangle nx h u v)
    · rw [e] at v
      rw [f] at u
      exact False.elim (T.no_triangle nx h v u)
  · intro v hv
    rcases (mem_filter.mp hv).2 with ⟨nr,p⟩|⟨nr,p⟩
    · have nr' : w.val ≠ T.root := fun e => nr (Subtype.ext e)
      exact ⟨T.up w.val,mem_filter.mpr ⟨mem_univ _, Or.inl ⟨nr',rfl⟩⟩,p⟩
    · have nr' : v.val ≠ T.root := fun e => nr (Subtype.ext e)
      have e : T.up v.val = w.val := (T.away nx h).mp p
      exact ⟨v.val,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨nr',e⟩⟩,Subtype.ext (T.keep nx v.property)⟩

theorem contracted_phylo (tip : X → V) (bin : T.Binary tip) :
    (T.contract nx).Phylo (T.collapse nx ∘ tip) := by
  let w : {v : V // v ≠ x} := ⟨T.up x,T.up_ne nx⟩
  let d := (T.contract nx).degree (T.collapse nx ∘ tip)
  have other (v) (ne : v ≠ w) : d v = 3 :=
    (T.away_degree nx tip v (fun h => ne (Subtype.ext h))).trans (bin _)
  intro v
  by_cases eq : v = w
  · subst v
    change 3 ≤ d w
    have s := (T.contract nx).degree_sum (T.collapse nx ∘ tip)
    change (∑ i, d i) + 2 = _ at s
    rw [← sum_erase_add _ d (mem_univ w)] at s
    have outside : (∑ i ∈ univ.erase w, d i) = ∑ _i ∈ univ.erase w, (3:ℕ) :=
      sum_congr rfl (fun i hi => other i (mem_erase.mp hi).1)
    rw [outside,sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem (mem_univ w),card_univ] at s
    have a := T.binary_size bin
    have pos : 0 < Fintype.card {v : V // v ≠ x} := Fintype.card_pos_iff.mpr ⟨w⟩
    have b := Fintype.card_subtype_lt (p := fun i => i ≠ x) (x := x) (fun bad => bad rfl)
    omega
  exact (other _ eq).ge

end
end SempleSteel.Core

/-! ## 14. Lower -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section

variable {X V C S : Type} {T : Core V} {tip : X → V}
    (χ : X → C → S) (R : Regions T C S)

/-- Both endpoints of the edge belong to different states actually represented
by leaves. The indexing vertex is the lower endpoint. -/
def Distinguished (i : C) (x : V) : Prop :=
  ∃ a b : X, R.has i (χ a i) x ∧ R.has i (χ b i) (T.up x) ∧ χ a i ≠ χ b i

variable [Fintype X] [Fintype V]

theorem necessary (bin : T.Binary tip) (defn : Defines T tip χ)
    (valid : ∀ l i, Repeated χ i (χ l i) → R.has i (χ l i) (tip l))
    (x : V) (nx : x ≠ T.root) : ∃ i, Distinguished χ R i x := by
  by_contra no
  let P := fun i s v => (∃ l, χ l i = s) ∧ R.has i s v
  have cv (i) (s) : T.Convex (P i s) := by
    intro a b ha hb ne d
    exact ⟨ha.1,R.convex i s ha.2 hb.2 ne d⟩
  have safe : ∀ i s t, P i s x → P i t (T.up x) → s = t := by
    rintro i s t ⟨⟨a,rfl⟩,h⟩ ⟨⟨b,rfl⟩,g⟩
    by_contra e
    exact no ⟨i,a,b,h,g,e⟩
  let U : Regions (T.contract nx) C S :=
    { has := fun i s => T.push nx (P i s)
      convex := fun i s => T.push_convex nx (cv i s)
      unique := by
        rintro i s t w ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
        rcases T.collapse_eq nx (ea.trans eb.symm) with e|⟨f,g⟩|⟨f,g⟩
        · subst b
          exact R.unique ha.2 hb.2
        · subst a; subst b
          exact safe _ _ _ ha hb
        · subst b; subst a
          exact (safe _ _ _ hb ha).symm }
  have disp : Displays (T.contract nx) (T.collapse nx ∘ tip) χ := by
    exact ⟨U,fun l i h => ⟨tip l,⟨⟨l,rfl⟩,valid l i h⟩,rfl⟩⟩
  obtain ⟨f,_⟩ := defn.2 _ _ _ (T.contracted_phylo nx tip bin) disp
  have lt := Fintype.card_subtype_lt (p := fun z => z ≠ x) (x := x) (fun bad => bad rfl)
  exact lt.ne (Fintype.card_congr f).symm

omit [Fintype V] in
/-- A state used at the lower endpoint of a distinguished edge can occur
there for only one edge. All vertices of its region are at least as deep. -/
theorem first_entry {i : C} {s t : S} {x y : V}
    (hx : R.has i s x) (hp : R.has i t (T.up x)) (ne : s ≠ t)
    (hy : R.has i s y) (d : T.depth y ≤ T.depth x) : x = y := by
  by_contra bad
  exact ne (R.unique (R.convex _ _ hx hy bad d) hp)

omit [Fintype V] in
theorem per_character (i : C) {r : ℕ} (size : StateBound χ r)
    (A : Finset V) (dist : ∀ x ∈ A, x ≠ T.root ∧ Distinguished χ R i x) :
    A.card ≤ r-1 := by
  by_cases em : A.Nonempty
  · obtain ⟨x,hx,lo⟩ := exists_min_image A T.depth em
    obtain ⟨nr,a,b,_,par,_⟩ := dist x hx
    let B := univ.image (fun l => χ l i)
    have used : χ b i ∈ B := mem_image.mpr ⟨b,mem_univ _,rfl⟩
    have choices : ∀ y, ∃ l : X, y ∈ A → R.has i (χ l i) y ∧
        ∃ m, R.has i (χ m i) (T.up y) ∧ χ l i ≠ χ m i := by
      intro y
      by_cases h : y ∈ A
      · obtain ⟨_,l,m,p,q,ne⟩ := dist y h
        exact ⟨l,fun _ => ⟨p,m,q,ne⟩⟩
      exact ⟨a,fun t => False.elim (h t)⟩
    choose f hf using choices
    have sub : A.card ≤ (B.erase (χ b i)).card := by
      apply card_le_card_of_injOn (fun y => χ (f y) i)
      · intro y hy
        obtain ⟨hy',m,g,e⟩ := hf y hy
        apply mem_erase.mpr
        refine ⟨?_,mem_image.mpr ⟨f y,mem_univ _,rfl⟩⟩
        intro eq
        have lit := (T.decreases _ nr).trans_le (lo y hy)
        change χ (f y) i = χ b i at eq
        have same : R.has i (χ (f y) i) (T.up x) := eq.symm ▸ par
        have bad := first_entry R hy' g e same lit.le
        exact lit.ne (congrArg T.depth bad.symm)
      intro y hy z hz eq
      obtain ⟨h,m,p,d⟩ := hf y hy
      obtain ⟨g,n,q,e⟩ := hf z hz
      change χ (f y) i = χ (f z) i at eq
      rcases le_total (T.depth z) (T.depth y) with l|l
      · exact first_entry R h p d (eq.symm ▸ g : R.has i (χ (f y) i) z) l
      exact (first_entry R g q e (eq ▸ h : R.has i (χ (f z) i) y) l).symm
    rw [card_erase_of_mem used] at sub
    exact sub.trans (Nat.sub_le_sub_right (size i) _)
  rw [not_nonempty_iff_eq_empty.mp em, card_empty]
  exact Nat.zero_le _

/-- The Semple–Steel counting lower bound for arbitrary convex partitions. -/
theorem counting_lower [Fintype C] (bin : T.Binary tip) (defn : Defines T tip χ)
    {r : ℕ} (size : StateBound χ r) :
    Fintype.card X - 3 ≤ Fintype.card C * (r-1) := by
  obtain ⟨D,hD⟩ := defn.1
  let A := fun i => (univ.erase T.root).filter (Distinguished χ D i)
  have b (i : C) : (A i).card ≤ r-1 := by
    apply per_character χ D i size
    intro x hx
    exact ⟨(mem_erase.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have cover : univ.erase T.root ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨i,hi⟩ := necessary χ D bin defn hD x (mem_erase.mp hx).1
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  have h := (card_le_card cover).trans (card_biUnion_le_card_mul univ A (r-1) (fun i _ => b i))
  rw [card_erase_of_mem (mem_univ _),card_univ,card_univ] at h
  rw [T.binary_size bin |>.symm]
  omega

end
end SempleSteel

/-! ## 15. Exact -/

namespace SempleSteel

variable {X V : Type} [Fintype X] [Fintype V] (T : Core V) (tip : X → V)

def Optimal (r : ℕ) : Prop :=
  Attains T tip r (target (Fintype.card X) r) ∧
  ∀ k, Attains T tip r k → target (Fintype.card X) r ≤ k

theorem optimal_of_attains {r : ℕ} (hr : 2 ≤ r) (n : 4 ≤ Fintype.card X)
    (bin : T.Binary tip) (upper : Attains T tip r (target (Fintype.card X) r)) :
    Optimal T tip r := by
  refine ⟨upper,?_⟩
  rintro k ⟨S,χ,bound,defn⟩
  have h := counting_lower χ bin defn bound
  rw [Fintype.card_fin] at h
  exact (target_iff n hr).mpr h

/-- Exact minimality on *each* binary tree in the uniform linear range. -/
theorem linear_optimal {r : ℕ} (hr : 2 ≤ r)
    (n : 15*(r-1)+4 ≤ Fintype.card X) (bin : T.Binary tip) : Optimal T tip r :=
  optimal_of_attains T tip hr (by omega) bin (linear_upper T tip bin hr n)

/-- All binary trees with n labels have the optimum in question. -/
def ExactAt (n r : ℕ) : Prop :=
  ∀ (X V : Type) [Fintype X] [Fintype V] (T : Core V) (tip : X → V),
    Fintype.card X = n → T.Binary tip → Optimal T tip r

/-- The unrestricted threshold question, including failure one size earlier. -/
def SharpThreshold : Prop :=
  ∀ r : ℕ, 4 ≤ r → (¬ ExactAt (3*r) r) ∧ ∀ n, 3*r+1 ≤ n → ExactAt n r

theorem linear_range (n r : ℕ) (hr : 2 ≤ r) (hn : 15*(r-1)+4 ≤ n) : ExactAt n r := by
  intro X V iX iV U u eq bin
  exact linear_optimal U u hr (eq.symm ▸ hn) bin

theorem reduction : SharpThreshold ↔
    ((∀ r : ℕ, 4 ≤ r → ¬ ExactAt (3*r) r) ∧
     ∀ (X V : Type) [Fintype X] [Fintype V] (T : Core V) (t : X → V), Remaining T t) := by
  constructor
  · intro h
    refine ⟨fun r hr => (h r hr).1, ?_⟩
    intro Y W iY iW U u
    apply (upper_iff_remaining U u).mp
    intro r hr n b
    exact ((h r hr).2 _ n Y W U u rfl b).1
  rintro ⟨low,small⟩ r hr
  refine ⟨low r hr,?_⟩
  intro n hn Y W iY iW U u eq b
  have up := (upper_iff_remaining U u).mpr (small Y W U u)
  exact optimal_of_attains U u (by omega) (by omega) b (up r hr (by omega) b)

/-- Six-state specialization of the uniform theorem. -/
theorem six_state (n : ℕ) (hn : 79 ≤ n) : ExactAt n 6 :=
  linear_range n 6 (by decide) hn

#print axioms counting_lower
#print axioms linear_range
#print axioms reduction
end SempleSteel

/-! ## 16. Equivalence with disjoint state hulls -/

namespace SempleSteel
namespace Core
variable {V : Type} (T : Core V)

/-- A finite walk using only vertices of P and undirected tree edges. -/
inductive Within (P : V → Prop) : V → V → Prop
  | stay {v} : P v → Within P v v
  | next {v w z} : Within P v w → T.Adj w z → P z → Within P v z

def Joined (P : V → Prop) : Prop :=
  ∀ ⦃x y⦄, P x → P y → T.Within P x y

inductive Below (x : V) : V → Prop
  | here : Below x x
  | down {y z} : Below x y → T.Child y z → Below x z

theorem joined_convex {P : V → Prop} (h : T.Joined P) : T.Convex P := by
  intro x y hx hy ne d
  by_contra no
  have descent {v : V} (path : T.Within P x v) : T.Below x v := by
    induction path with
    | stay _ => exact .here
    | @next w z _ edge pz b =>
      rcases edge with ⟨_,rfl⟩ | e
      · cases b with
        | here => exact False.elim (no pz)
        | down p q => exact q.2.symm ▸ p
      exact .down b e
  have farther {v : V} (b : T.Below x v) : v = x ∨ T.depth x < T.depth v := by
    induction b with
    | here => exact Or.inl rfl
    | down _ e ih =>
      right
      have lt := T.child_step e
      rcases ih with eq|lt'
      · rw [eq] at lt
        exact lt
      exact lt'.trans lt
  exact (farther (descent (h hx hy))).elim (Ne.symm ne) d.not_gt

theorem convex_joined {P : V → Prop} (cv : T.Convex P) : T.Joined P := by
  have prepend {a b z : V} (pa : P a) (ab : T.Adj a b)
      (path : T.Within P b z) : T.Within P a z := by
    induction path with
    | stay pb => exact .next (.stay pa) ab pb
    | next _ e p ih => exact .next ih e p
  suffices aux : ∀ n a b, T.depth a + T.depth b < n → P a → P b →
      T.Within P a b from fun x y hx hy => aux _ x y (Nat.lt_succ_self _) hx hy
  intro n
  induction n with
  | zero => intro a b lt; omega
  | succ n ih =>
    intro a b lt p q
    by_cases eq : a = b
    · subst b; exact .stay p
    rcases le_total (T.depth b) (T.depth a) with h|h
    · have nr := T.step eq h
      have drop := T.decreases _ nr
      exact prepend p (Or.inl ⟨nr,rfl⟩) (ih _ _ (by omega) (cv p q eq h) q)
    have nr := T.step (Ne.symm eq) h
    have drop := T.decreases _ nr
    exact .next (ih a (T.up b) (by omega) p (cv q p (Ne.symm eq) h)) (Or.inr ⟨nr,rfl⟩) q

end Core

variable {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S)

/-- The internal part of a state's spanning subtree is the intersection
of all connected regions containing the necessary leaf neighbours. -/
def Hull (i : C) (s : S) (x : V) : Prop :=
  ∀ P : V → Prop, T.Joined P →
    (∀ l, χ l i = s → Repeated χ i s → P (tip l)) → P x

theorem hull_convex (i : C) (s : S) : T.Convex (Hull T tip χ i s) := by
  intro x y hx hy ne d P conn incl
  exact T.joined_convex conn (hx _ conn incl) (hy _ conn incl) ne d

theorem singleton_empty {i : C} {s : S} (h : ¬ Repeated χ i s) (v : V) :
    ¬ Hull T tip χ i s v := by
  intro m
  exact m (fun _ => False) (fun _ _ hx => False.elim hx) (fun _ _ e => h e)

/-- No two state hulls of the same character share an internal vertex.
Leaf labels are assigned by a function, so cannot be shared either. -/
def DisjointHulls : Prop :=
  ∀ i s t x, Hull T tip χ i s x → Hull T tip χ i t x → s = t

theorem display_iff : Displays T tip χ ↔ DisjointHulls T tip χ := by
  constructor
  · rintro ⟨R,h⟩ i s t x a b
    have incl (u : S) (p : Hull T tip χ i u x) : R.has i u x := by
      apply p _ (T.convex_joined (R.convex i u))
      rintro l rfl e
      exact h l i e
    exact R.unique (incl _ a) (incl _ b)
  intro h
  let R : Regions T C S :=
    { has := Hull T tip χ
      convex := hull_convex T tip χ
      unique := fun i s t x => h i s t x }
  refine ⟨R, ?_⟩
  intro l i rep P _ incl
  exact incl l rfl rep

/-- The uniqueness target expressed directly by disjointness of hulls. -/
theorem defines_iff [Fintype X] : Defines T tip χ ↔
    (DisjointHulls T tip χ ∧ ∀ (W : Type) [Fintype W] (U : Core W) (tip' : X → W),
      U.Phylo tip' → DisjointHulls U tip' χ → SameTree T U tip tip') := by
  unfold Defines
  simp only [display_iff]

#print axioms defines_iff
end SempleSteel
