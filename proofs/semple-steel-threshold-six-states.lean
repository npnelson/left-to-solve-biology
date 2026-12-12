import Statements.«semple-steel-threshold-six-states»
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# The Semple–Steel threshold

A. Disjoint state regions, reconstruction and the counting bound.
B. Branch induction, finite tables for four and five colours, and a uniform
   construction for every larger palette.
C. A family of snowflakes on 3r leaves that no three characters define.
D. A verified executable construction and the exact threshold statement.

Conjecture 7.1 of Li and Long, arXiv:2606.06905. The obstruction in C
proves the needed case of the snowflake result of Huber, Linz, Moulton
and Semple. All finite recipes are checked by kernel reduction.
-/

/-! ## A. Reconstruction and lower bound -/

/-! ### 1. Core -/

/-! A phylogenetic tree is represented by its internal tree and a map
from labels to their neighbours. The root orients edges only. -/
namespace SempleSteel

namespace Core

theorem flip {V : Type} (T : Core V) {x y : V} (h : T.Adj x y) : T.Adj y x := Or.symm h

theorem ne_of_adj {V : Type} (T : Core V) {x y : V} (h : T.Adj x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h <;> exact (T.decreases x h.1).ne (congrArg T.depth h.2)

theorem step {V : Type} (T : Core V) {x y : V} (ne : x ≠ y) (d : T.depth y ≤ T.depth x) :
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
def Convex {V : Type} (T : Core V) (P : V → Prop) : Prop :=
  ∀ ⦃x y⦄, P x → P y → x ≠ y → T.depth y ≤ T.depth x → P (T.up x)

def Meets {V : Type} (P Q : V → Prop) : Prop := ∃ v, P v ∧ Q v

def Top {V : Type} (T : Core V) (P : V → Prop) (x : V) : Prop :=
  P x ∧ ∀ y, P y → T.depth x ≤ T.depth y

theorem top_exists {V : Type} (T : Core V) {P : V → Prop}
    [Fintype V] (nonempty : ∃ v, P v) : ∃ v, T.Top P v := by
  classical
  obtain ⟨v, hv⟩ := nonempty
  have hn : (Finset.univ.filter P).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨x, hx, hm⟩ := Finset.exists_min_image _ T.depth hn
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun y hy =>
    hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

/-- The deeper top of intersecting subtrees belongs to both. -/
theorem overlap {V : Type} (T : Core V) {x y : V} {P Q : V → Prop}
    [Fintype V] (p : T.Convex P) (q : T.Convex Q)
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
theorem helly {V : Type} (T : Core V) [Fintype V] {I : Type} [Fintype I] [Nonempty I]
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
theorem bridge {V : Type} (T : Core V) {P Q A B : V → Prop}
    [Fintype V] (p : T.Convex P) (q : T.Convex Q)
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

/-! ### 2. Rigidity -/

namespace SempleSteel
namespace Core

def owner {V : Type} (T : Core V) (x y : V) := if T.depth y < T.depth x then x else y

theorem owner_spec {V : Type} (T : Core V) {x y : V} (e : T.Adj x y) :
    T.owner x y ≠ T.root ∧
    ((T.owner x y = x ∧ T.up (T.owner x y) = y) ∨
     (T.owner x y = y ∧ T.up (T.owner x y) = x)) := by
  rcases e with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [owner, if_pos (T.decreases _ h)]
    exact ⟨h, Or.inl ⟨rfl,rfl⟩⟩
  · rw [owner, if_neg (T.decreases _ h).asymm]
    exact ⟨h, Or.inr ⟨rfl,rfl⟩⟩

theorem owner_endpoints {V : Type} (T : Core V) {a b c d : V}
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
theorem reflects {V W : Type} [Fintype V] [Fintype W] (T : Core V) (U : Core W)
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

/-! ### 3. Uniqueness -/

namespace SempleSteel
open Core

namespace Core

/-- If a convex set induces a matching, it is empty, a singleton, or an edge. -/
theorem matching {V : Type} (T : Core V) {P : V → Prop} (cv : T.Convex P)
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
theorem two {V : Type} (T : Core V) {P : V → Prop} (cv : T.Convex P) {x y : V} (hx : P x) (hy : P y)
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

def Fact {V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    (x : V) (i j : C) : Prop :=
  Meets (R.has i (D.value x i)) (R.has j (D.value x j))

def Full {V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    (x : V) := ∀ i j, Fact D R x i j

def Respects {X V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    (tip : X → V) (tip' : X → W) :=
  ∀ l i, R.has i (D.value (tip l) i) (tip' l)

theorem full_at_tip {X V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    {tip : X → V} {tip' : X → W}
    (h : Respects D R tip tip') (l : X) : Full D R (tip l) :=
  fun i j => ⟨tip' l, h l i, h l j⟩

theorem transfer {V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    {x y : V} {i j : C}
    (hi : D.value x i = D.value y i) (hj : D.value x j = D.value y j) :
    Fact D R x i j ↔ Fact D R y i j := by
  unfold Fact
  rw [hi, hj]

theorem inferPair {V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    [Fintype W] {x y : V} {a i j : C}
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

theorem separates {V C S : Type} {T : Core V} (D : Cuts T C S)
    {x y : V} (h : ∀ i, D.value x i = D.value y i) : x = y := by
  by_contra ne
  have aux {x y : V} (n : x ≠ y) (d : T.depth y ≤ T.depth x)
      (eq : ∀ i, D.value x i = D.value y i) : False := by
    obtain ⟨a,ha,_⟩ := D.change (x := x) (y := T.up x) (Or.inl ⟨T.step n d,rfl⟩)
    exact ha (D.convex a (D.value x a) rfl (eq a).symm n d).symm
  rcases le_total (T.depth y) (T.depth x) with d|d
  · exact aux ne d h
  exact aux (Ne.symm ne) d (fun i => (h i).symm)

theorem fibre {V C S : Type} {T : Core V} (D : Cuts T C S) {x y : V} (a : C) (ne : x ≠ y)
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
theorem full_unique {X V W C S : Type} {T : Core V} {U : Core W} (D : Cuts T C S) (R : Regions U C S)
    [Fintype V] [Fintype W] [Fintype C] [Nonempty C]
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

/-! ### 4. Counting -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section

namespace Core

def inside {V : Type} (T : Core V) (A : Finset V) := A.filter (fun x => x ≠ T.root ∧ T.up x ∈ A)

theorem incidence {V : Type} (T : Core V) (A : Finset V) :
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

theorem inside_lt {V : Type} (T : Core V) (A : Finset V) (ne : A.Nonempty) :
    (T.inside A).card < A.card := by
  obtain ⟨v,hv,lo⟩ := exists_min_image A T.depth ne
  apply card_lt_card
  refine ⟨filter_subset _ _, fun le => ?_⟩
  obtain ⟨_,nr,hu⟩ := mem_filter.mp (le hv)
  exact (lo _ hu).not_gt (T.decreases _ nr)

theorem degree_sum {V X : Type} (T : Core V) [Fintype X] [Fintype V] (tip : X → V) :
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

theorem phylo_size {V X : Type} (T : Core V) [Fintype X] [Fintype V] {tip : X → V} (h : T.Phylo tip) :
    Fintype.card V + 2 ≤ Fintype.card X := by
  have a := T.degree_sum tip
  have b : ∑ _v : V, (3:ℕ) ≤ ∑ v, T.degree tip v :=
    sum_le_sum (fun v _ => h v)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b
  omega

theorem binary_size {V X : Type} (T : Core V) [Fintype X] [Fintype V] {tip : X → V} (h : T.Binary tip) :
    Fintype.card V + 2 = Fintype.card X := by
  have a := T.degree_sum tip
  simp only [show ∀ v, T.degree tip v = 3 from h, sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at a
  omega

end Core
end
end SempleSteel

/-! ### 5. Characters -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section

/-- Convex characters, using disjoint connected extensions on the internal core.
Empty states and singleton blocks need no internal vertices. -/
def Displays {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S) : Prop :=
  ∃ R : Regions T C S, ∀ l i, Repeated χ i (χ l i) → R.has i (χ l i) (tip l)

/-- Label-preserving uniqueness against every finite competitor of minimum
internal degree three, whose internal root is immaterial. -/
def Defines {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S) [Fintype X] : Prop :=
  Displays T tip χ ∧ ∀ (W : Type) [Fintype W] (U : Core W) (tip' : X → W),
    U.Phylo tip' → Displays U tip' χ → SameTree T U tip tip'

namespace Cuts

def chars {X V C S : Type} {T : Core V} (D : Cuts T C S) (tip : X → V)
    (l : X) : C → S := D.value (tip l)

theorem displays {X V C S : Type} {T : Core V} (D : Cuts T C S) (tip : X → V) : Displays T tip (D.chars tip) := by
  let R : Regions T C S :=
    { has := fun i s v => D.value v i = s
      convex := D.convex
      unique := fun _ _ _ _ h g => h.symm.trans g }
  exact ⟨R,fun _ _ _ => rfl⟩

/-- Restrict the degree sum to a single state. At most one edge leaves the
state at any vertex by properness, and a nonempty induced forest with m
vertices has fewer than m edges. -/
theorem state_size {X V C S : Type} {T : Core V} (D : Cuts T C S) (tip : X → V) [Fintype X] [Fintype V]
    (binary : T.Binary tip) (v : V) (i : C) :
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

theorem repeated {X V C S : Type} {T : Core V} (D : Cuts T C S) (tip : X → V) [Fintype X] [Fintype V]
    (binary : T.Binary tip) (l : X) (i : C) :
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
theorem defines_of_full {X V C S : Type} {T : Core V} (D : Cuts T C S) (tip : X → V) [Fintype X] [Fintype V]
    [Fintype C] [Nonempty C] (binary : T.Binary tip)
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

/-! ### 6. Colour -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core

/-- The index of an internal edge is its endpoint further from the root.
The colour c(root) is ignored. -/
def Proper {V C : Type} (T : Core V) (c : V → C) : Prop := ∀ ⦃x y z : V⦄, T.Adj x y → T.Adj x z →
  c (T.owner x y) = c (T.owner x z) → y = z

/-- The component identifier after deleting colour i is the uppermost
vertex reachable without crossing such an edge. -/
def tag {V C : Type} (T : Core V) (c : V → C) (v : V) (i : C) : V :=
  if _e : v = T.root then v
  else if c v = i then v else tag T c (T.up v) i
termination_by T.depth v
decreasing_by exact T.decreases v _e

theorem tag_bounds {V C : Type} (T : Core V) (c : V → C) (i : C) (v : V) :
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

theorem tag_le {V C : Type} (T : Core V) (c : V → C)
    (i : C) (v : V) : T.depth (T.tag c v i) ≤ T.depth v := by
  rcases (T.tag_bounds c i v).1 with e|e
  · exact le_of_eq (congrArg T.depth e)
  exact e.le

theorem tag_convex {V C : Type} (T : Core V) (c : V → C) (i : C) (s : V) :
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

theorem owner_child {V : Type} (T : Core V) {x : V} (nr : x ≠ T.root) :
    T.owner x (T.up x) = x := if_pos (T.decreases x nr)

theorem tag_edge {V C : Type} (T : Core V) (c : V → C) {x y : V} (h : T.Adj x y) (i : C) :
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

def cuts {V C : Type} (T : Core V) (c : V → C) (h : T.Proper c) : Cuts T C V where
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

def edgesOf {V C : Type} (T : Core V) (c : V → C) [Fintype V]
    (i : C) : Finset V := (univ.erase T.root).filter (fun v => c v = i)
def load {V C : Type} (T : Core V) (c : V → C) [Fintype V] (i : C) : ℕ := (T.edgesOf c i).card

theorem state_bound {V C X : Type} (T : Core V) (c : V → C) [Fintype V] [Fintype X]
    (h : T.Proper c) (tip : X → V) (i : C) :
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

theorem total {V C : Type} (T : Core V) (c : V → C) [Fintype V]
    [Fintype C] : (∑ i, T.load c i) + 1 = Fintype.card V := by
  unfold load edgesOf
  rw [sum_card_fiberwise_eq_card_filter _ _ c]
  simp only [mem_univ,filter_true]
  exact card_erase_add_one (mem_univ _)

def Equitable {V C : Type} (T : Core V) (c : V → C) [Fintype V] : Prop := ∀ i j, T.load c i ≤ T.load c j + 1

theorem load_bound {V C : Type} (T : Core V) (c : V → C) [Fintype V]
    [Fintype C] {r : ℕ} (pos : 0 < r) (h : T.Equitable c)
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

/-! ### 7. Propagation -/

namespace SempleSteel
open Finset
open scoped Classical

namespace Core

def Child {V : Type} (T : Core V) (x y : V) : Prop := y ≠ T.root ∧ T.up y = x

theorem owner_down {V : Type} (T : Core V) {x y : V} (h : T.Child x y) : T.owner x y = y := by
  obtain ⟨nr,rfl⟩ := h
  exact if_neg (T.decreases _ nr).asymm

theorem child_adj {V : Type} (T : Core V) {x y : V} (h : T.Child x y) : T.Adj x y := Or.inr h

theorem child_step {V : Type} (T : Core V) {x y : V} (h : T.Child x y) : T.depth x < T.depth y := by
  rw [← h.2]
  exact T.decreases _ h.1

theorem below {V : Type} (T : Core V) [Fintype V] (P : V → Prop)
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

namespace SempleSteel
open Finset
open scoped Classical
namespace Core

theorem across {V C : Type} {T : Core V} {c : V → C} (pr : T.Proper c)
    {v y : V} (h : T.Child v y) {i : C} (ne : i ≠ c y) :
    (T.cuts c pr).value v i = (T.cuts c pr).value y i := by
  by_contra no
  have e := (T.tag_edge c (T.child_adj h) i).1 no
  rw [T.owner_down h] at e
  exact ne e.symm

theorem down_change {V C : Type} {T : Core V} {c : V → C} (pr : T.Proper c)
    {v y : V} (h : T.Child v y) :
    (T.cuts c pr).value v (c y) ≠ (T.cuts c pr).value y (c y) :=
  (T.tag_edge c (T.child_adj h) _).2 (congrArg c (T.owner_down h))

end Core
end SempleSteel

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section

def kids {V : Type} [Fintype V] (T : Core V) (x : V) := univ.filter (T.Child x)

theorem kids_iff {V : Type} [Fintype V] (T : Core V)
    {x y : V} : y ∈ T.kids x ↔ T.Child x y := by simp [kids]

theorem kids_below {V X : Type} [Fintype V] (T : Core V) [Fintype X] {tip : X → V}
    (binary : T.Binary tip) (x : V) (nr : x ≠ T.root) :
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

end
end SempleSteel.Core

/-! ### 8. Threshold -/

namespace SempleSteel
open Finset
open scoped Classical

/-- k indexed characters suffice on the given tree. States may use arbitrary
identifiers. Only the number of different identifiers appearing on leaves counts. -/
def Attains {X V : Type} [Fintype X] (T : Core V) (tip : X → V) (r k : ℕ) : Prop :=
  ∃ (S : Type) (χ : X → Fin k → S), StateBound χ r ∧ Defines T tip χ

theorem target_iff {n r k : ℕ} (hn : 4 ≤ n) (hr : 2 ≤ r) :
    target n r ≤ k ↔ n-3 ≤ k*(r-1) := by
  have pos : 0 < r-1 := by omega
  unfold target
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul pos]
  omega

end SempleSteel

/-! ### 9. Contraction -/

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section

theorem up_ne {V : Type} (T : Core V) {v : V} (nr : v ≠ T.root) : T.up v ≠ v :=
  fun e => (T.decreases v nr).ne (congrArg T.depth e)

def collapse {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) (v : V) : {z : V // z ≠ x} :=
  if h : v = x then ⟨T.up x,T.up_ne nx⟩ else ⟨v,h⟩

theorem keep {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root)
    {v : V} (h : v ≠ x) : (T.collapse nx v).val = v := by
  simp [collapse,h]

theorem move {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) : (T.collapse nx x).val = T.up x := by simp [collapse]

theorem lower {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root)
    (v : V) : T.depth (T.collapse nx v).val ≤ T.depth v := by
  by_cases h : v = x
  · subst v; rw [T.move nx]; exact (T.decreases x nx).le
  rw [T.keep nx h]

def contract {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) : Core {v : V // v ≠ x} where
  root := ⟨T.root,nx.symm⟩
  up v := T.collapse nx (T.up v.val)
  depth v := T.depth v.val
  fixed := by
    apply Subtype.ext
    exact (T.keep nx (v := T.up T.root) (by rw [T.fixed]; exact nx.symm)).trans T.fixed
  decreases v ne := by
    have h : v.val ≠ T.root := fun e => ne (Subtype.ext e)
    exact lt_of_le_of_lt (T.lower nx _) (T.decreases _ h)

theorem collapse_eq {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root)
    {u v : V} (e : T.collapse nx u = T.collapse nx v) :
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

def push {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) (P : V → Prop) (w : {v : V // v ≠ x}) :=
  ∃ v, P v ∧ T.collapse nx v = w

theorem push_convex {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) {P : V → Prop} (cv : T.Convex P) :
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

/-! ### 10. Degree -/

namespace SempleSteel.Core
open Finset
open scoped Classical
noncomputable section

theorem away {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root)
    {w : {v : V // v ≠ x}} (h : w.val ≠ T.up x) {a : V} :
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

theorem no_triangle {V : Type} (T : Core V) {x : V} (nx : x ≠ T.root) {v : V} (h : v ≠ T.up x)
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

theorem away_degree {V X : Type} (T : Core V) {x : V} (nx : x ≠ T.root) [Fintype V] [Fintype X]
    (tip : X → V) (w : {v : V // v ≠ x}) (h : w.val ≠ T.up x) :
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

theorem contracted_phylo {V X : Type} (T : Core V) {x : V} (nx : x ≠ T.root) [Fintype V] [Fintype X]
    (tip : X → V) (bin : T.Binary tip) :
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

/-! ### 11. Lower -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section

/-- Both endpoints of the edge belong to different states actually represented
by leaves. The indexing vertex is the lower endpoint. -/
def Distinguished {X V C S : Type} {T : Core V} (χ : X → C → S) (R : Regions T C S)
    (i : C) (x : V) : Prop :=
  ∃ a b : X, R.has i (χ a i) x ∧ R.has i (χ b i) (T.up x) ∧ χ a i ≠ χ b i

theorem necessary {X V C S : Type} {T : Core V} {tip : X → V} (χ : X → C → S) (R : Regions T C S) [Fintype X] [Fintype V]
    (bin : T.Binary tip) (defn : Defines T tip χ)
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

/-- A state used at the lower endpoint of a distinguished edge can occur
there for only one edge. All vertices of its region are at least as deep. -/
theorem first_entry {V C S : Type} {T : Core V} (R : Regions T C S) {i : C} {s t : S} {x y : V}
    (hx : R.has i s x) (hp : R.has i t (T.up x)) (ne : s ≠ t)
    (hy : R.has i s y) (d : T.depth y ≤ T.depth x) : x = y := by
  by_contra bad
  exact ne (R.unique (R.convex _ _ hx hy bad d) hp)

theorem per_character {X V C S : Type} {T : Core V} (χ : X → C → S) (R : Regions T C S) [Fintype X]
    (i : C) {r : ℕ} (size : StateBound χ r)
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
theorem counting_lower {X V C S : Type} {T : Core V} {tip : X → V} (χ : X → C → S) [Fintype X] [Fintype V]
    [Fintype C] (bin : T.Binary tip) (defn : Defines T tip χ)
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

/-! ### 12. Exact -/

namespace SempleSteel

def Optimal {X V : Type} [Fintype X] (T : Core V) (tip : X → V) (r : ℕ) : Prop :=
  Attains T tip r (target (Fintype.card X) r) ∧
  ∀ k, Attains T tip r k → target (Fintype.card X) r ≤ k

theorem optimal_of_attains {X V : Type} [Fintype X] [Fintype V] (T : Core V) (tip : X → V)
    {r : ℕ} (hr : 2 ≤ r) (n : 4 ≤ Fintype.card X)
    (bin : T.Binary tip) (upper : Attains T tip r (target (Fintype.card X) r)) :
    Optimal T tip r := by
  refine ⟨upper,?_⟩
  rintro k ⟨S,χ,bound,defn⟩
  have h := counting_lower χ bin defn bound
  rw [Fintype.card_fin] at h
  exact (target_iff n hr).mpr h

/-- All binary trees with n labels have the optimum in question. -/
def ExactAt (n r : ℕ) : Prop :=
  ∀ (X V : Type) [Fintype X] [Fintype V] (T : Core V) (tip : X → V),
    Fintype.card X = n → T.Binary tip → Optimal T tip r

/-- The unrestricted threshold question, including failure one size earlier. -/
def SharpThreshold : Prop :=
  ∀ r : ℕ, 4 ≤ r → (¬ ExactAt (3*r) r) ∧ ∀ n, 3*r+1 ≤ n → ExactAt n r

end SempleSteel

/-! ### 13. Equivalence with disjoint state hulls -/

namespace SempleSteel
namespace Core

inductive Below {V : Type} (T : Core V) (x : V) : V → Prop
  | here : Below T x x
  | down {y z} : Below T x y → T.Child y z → Below T x z

theorem joined_convex {V : Type} (T : Core V) {P : V → Prop} (h : T.Joined P) : T.Convex P := by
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

theorem convex_joined {V : Type} (T : Core V) {P : V → Prop} (cv : T.Convex P) : T.Joined P := by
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

theorem hull_convex {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S)
    (i : C) (s : S) : T.Convex (Hull T tip χ i s) := by
  intro x y hx hy ne d P conn incl
  exact T.joined_convex conn (hx _ conn incl) (hy _ conn incl) ne d

theorem singleton_empty {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S)
    {i : C} {s : S} (h : ¬ Repeated χ i s) (v : V) :
    ¬ Hull T tip χ i s v := by
  intro m
  exact m (fun _ => False) (fun _ _ hx => False.elim hx) (fun _ _ e => h e)

theorem display_iff {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S) : Displays T tip χ ↔ DisjointHulls T tip χ := by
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
theorem defines_iff {X V C S : Type} (T : Core V) (tip : X → V) (χ : X → C → S)
    [Fintype X] : Defines T tip χ ↔
    (DisjointHulls T tip χ ∧ ∀ (W : Type) [Fintype W] (U : Core W) (tip' : X → W),
      U.Phylo tip' → DisjointHulls U tip' χ → SameTree T U tip tip') := by
  unfold Defines
  simp only [display_iff]

end SempleSteel

/-! ## B. Recipes and the all-palette upper bound -/

namespace EquitableBranches
abbrev Pair := Nat × Nat
abbrev Profile := List Nat × List Pair
abbrev Row := List Profile
abbrev Choice := Nat × List Nat  -- index in row, then images of the colours
abbrev Rule := Nat × List (Choice × Choice)

def rows4 : List Row := [[],
  [([0,0,0,0],[(2,3)]),([2,0,1,1],[(2,3)])],
  [([0,0,0,0],[(1,3),(2,3)]),([2,0,1,1],[(0,3),(2,3)]),([2,0,1,1],[(1,3)])],
  [([0,0,0,0],[(1,3),(2,3)]),([1,0,1,2],[(2,3)]),([2,0,1,1],[(0,3),(1,3)])],
  [([1,0,0,0],[(2,3)])],
  [([0,0,0,1],[(2,3)]),([1,0,0,0],[(0,3),(2,3)])],
  [([1,0,0,1],[(2,3)])],
  [([1,0,0,1],[(0,3),(2,3)]),([1,0,0,1],[(1,2)])],
  [([0,0,1,1],[(2,3)]),([1,0,0,1],[(0,2),(1,2)]),([1,0,0,1],[(1,3),(2,3)])],
  [([1,0,1,1],[(2,3)])],
  [([1,0,1,1],[(1,3),(2,3)]),([2,0,0,1],[(0,3),(2,3)]),([2,0,0,1],[(1,2)])],
  [([0,1,1,1],[(1,3),(2,3)]),([1,0,1,1],[(0,3),(1,3)]),([1,0,1,1],[(1,3),(2,3)])]]
def rules4 : List Rule := [
  (4,[((0,[]),(0,[]))]),
  (4,[((0,[]),(0,[1,0,3,2]))]),
  (4,[((0,[]),(0,[1,2,0,3]))]),
  (4,[((0,[]),(0,[1,2,0,3]))]),
  (6,[((0,[]),(0,[3,0,2,1]))]),
  (6,[((0,[]),(0,[1,0,2,3]))]),
  (9,[((0,[]),(0,[2,0,1,3]))]),
  (9,[((0,[]),(0,[2,0,1,3]))]),
  (9,[((0,[]),(0,[1,0,3,2]))]),
  (1,[((0,[]),(0,[1,0,3,2])),((0,[]),(0,[2,1,3,0]))]),
  (1,[((0,[]),(0,[1,0,2,3])),((0,[]),(0,[2,1,0,3]))]),
  (1,[((0,[]),(1,[1,0,2,3])),((0,[]),(0,[1,2,0,3]))]),
  (4,[((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (4,[((1,[2,3,1,0]),(1,[3,2,0,1]))]),
  (5,[((0,[2,3,1,0]),(2,[3,0,2,1])),((0,[3,2,1,0]),(0,[2,3,1,0]))]),
  (6,[((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (6,[((0,[2,3,1,0]),(1,[3,2,0,1]))]),
  (11,[((1,[1,0,3,2]),(0,[3,1,0,2])),((0,[1,2,3,0]),(0,[3,1,0,2])),((0,[1,0,3,2]),(0,[3,1,0,2]))]),
  (9,[((0,[2,3,1,0]),(1,[3,1,0,2]))]),
  (9,[((0,[2,3,1,0]),(1,[3,0,1,2]))]),
  (2,[((0,[3,1,2,0]),(0,[1,0,3,2])),((0,[3,2,1,0]),(0,[2,1,3,0])),((0,[1,3,2,0]),(0,[3,1,2,0]))]),
  (1,[((1,[2,3,1,0]),(1,[3,2,0,1])),((1,[2,3,1,0]),(1,[3,2,1,0]))]),
  (1,[((0,[2,3,1,0]),(1,[3,0,2,1])),((0,[2,3,1,0]),(1,[3,1,2,0]))]),
  (5,[((2,[2,0,3,1]),(1,[3,2,0,1])),((2,[2,3,1,0]),(1,[3,2,0,1]))]),
  (4,[((2,[2,0,3,1]),(1,[3,2,1,0]))]),
  (6,[((1,[3,2,0,1]),(0,[2,3,1,0]))]),
  (6,[((2,[3,0,2,1]),(0,[2,3,1,0]))]),
  (9,[((2,[2,0,3,1]),(0,[3,2,1,0]))]),
  (9,[((2,[2,0,3,1]),(0,[3,2,1,0]))]),
  (11,[((2,[3,0,1,2]),(2,[1,3,0,2])),((2,[3,0,1,2]),(0,[1,3,2,0])),((0,[2,3,0,1]),(1,[3,0,1,2]))]),
  (1,[((2,[2,0,3,1]),(0,[3,2,1,0])),((2,[2,1,3,0]),(0,[3,2,1,0]))]),
  (3,[((2,[1,3,0,2]),(1,[3,1,0,2])),((2,[2,0,3,1]),(1,[3,2,1,0])),((1,[3,1,0,2]),(0,[1,3,2,0]))]),
  (3,[((0,[1,3,0,2]),(1,[3,0,1,2])),((2,[3,0,2,1]),(1,[2,1,3,0])),((1,[3,1,0,2]),(2,[1,3,2,0]))]),
  (4,[((2,[3,0,2,1]),(1,[2,3,1,0]))]),
  (7,[((0,[2,3,1,0]),(0,[3,2,1,0])),((1,[1,2,0,3]),(0,[2,1,3,0]))]),
  (6,[((2,[3,0,2,1]),(0,[2,3,1,0]))]),
  (9,[((2,[3,0,2,1]),(0,[2,3,1,0]))]),
  (10,[((0,[1,3,0,2]),(0,[3,1,0,2])),((0,[2,3,1,0]),(0,[3,2,1,0])),((1,[1,2,0,3]),(0,[2,1,3,0]))]),
  (11,[((2,[3,0,1,2]),(2,[1,3,0,2])),((2,[3,0,1,2]),(0,[1,3,2,0])),((0,[2,3,0,1]),(1,[3,0,1,2]))]),
  (1,[((2,[3,0,2,1]),(0,[2,3,1,0])),((2,[3,1,2,0]),(0,[2,3,1,0]))]),
  (1,[((1,[2,3,0,1]),(2,[3,1,0,2])),((1,[3,2,1,0]),(2,[2,1,0,3]))]),
  (2,[((0,[1,3,0,2]),(1,[3,0,1,2])),((0,[2,3,1,0]),(1,[3,1,2,0])),((1,[3,1,2,0]),(1,[1,0,3,2]))]),
  (9,[((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (9,[((0,[2,3,1,0]),(1,[3,2,0,1]))]),
  (1,[((0,[2,3,1,0]),(0,[3,2,0,1])),((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (1,[((0,[2,3,1,0]),(0,[3,2,0,1])),((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (2,[((0,[3,1,2,0]),(2,[1,3,0,2])),((0,[3,2,1,0]),(2,[2,3,1,0])),((0,[3,1,2,0]),(0,[1,3,2,0]))]),
  (4,[((0,[2,3,1,0]),(0,[3,2,1,0]))]),
  (5,[((0,[2,3,1,0]),(1,[3,2,0,1])),((0,[3,2,1,0]),(0,[2,3,1,0]))]),
  (5,[((0,[3,2,1,0]),(1,[2,0,3,1])),((0,[3,2,1,0]),(2,[2,3,1,0]))]),
  (10,[((0,[1,0,2,3]),(0,[3,1,0,2])),((0,[2,1,0,3]),(0,[3,2,1,0])),((0,[1,2,0,3]),(0,[2,1,3,0]))]),
  (1,[((1,[3,2,0,1]),(0,[2,3,0,1])),((1,[3,2,0,1]),(0,[2,3,1,0]))]),
  (1,[((0,[2,3,0,1]),(1,[3,1,0,2])),((0,[2,3,1,0]),(1,[3,1,0,2]))]),
  (1,[((0,[2,3,0,1]),(1,[3,0,1,2])),((0,[2,3,1,0]),(1,[3,0,1,2]))]),
  (4,[((1,[3,2,0,1]),(0,[2,3,1,0]))]),
  (5,[((0,[2,3,0,1]),(2,[3,1,0,2])),((1,[3,2,0,1]),(0,[2,3,1,0]))]),
  (4,[((0,[2,3,1,0]),(1,[3,0,2,1]))]),
  (4,[((0,[3,2,0,1]),(0,[2,3,1,0]))]),
  (4,[((0,[3,2,0,1]),(0,[2,3,1,0]))]),
  (5,[((0,[3,2,0,1]),(1,[2,0,1,3])),((0,[3,2,0,1]),(2,[2,3,1,0]))]),
  (7,[((0,[3,2,0,1]),(0,[2,1,3,0])),((0,[1,2,0,3]),(0,[2,1,3,0]))]),
  (6,[((0,[2,3,0,1]),(1,[3,2,1,0]))]),
  (6,[((0,[3,2,0,1]),(1,[2,1,3,0]))]),
  (5,[((0,[3,2,0,1]),(1,[2,1,0,3])),((1,[2,3,0,1]),(0,[3,2,1,0]))]),
  (4,[((1,[2,1,0,3]),(0,[3,2,1,0]))]),
  (6,[((1,[2,1,0,3]),(0,[3,2,1,0]))]),
  (8,[((0,[3,2,0,1]),(2,[2,1,0,3])),((0,[2,1,0,3]),(0,[1,2,3,0])),((0,[1,0,3,2]),(1,[3,1,2,0]))]),
  (8,[((1,[2,1,0,3]),(1,[3,0,2,1])),((0,[2,1,0,3]),(2,[1,2,3,0])),((0,[3,2,0,1]),(1,[2,1,0,3]))]),
  (4,[((1,[2,0,1,3]),(0,[3,2,1,0]))]),
  (6,[((1,[2,0,1,3]),(0,[3,2,1,0]))]),
  (6,[((0,[2,3,1,0]),(2,[3,1,0,2]))]),
  (7,[((1,[3,0,1,2]),(0,[2,3,1,0])),((0,[1,2,3,0]),(1,[2,0,1,3]))]),
  (10,[((0,[1,0,3,2]),(0,[3,1,2,0])),((0,[3,2,1,0]),(0,[2,1,3,0])),((0,[1,2,3,0]),(0,[2,1,3,0]))]),
  (9,[((0,[3,2,1,0]),(2,[2,1,0,3]))]),
  (11,[((0,[1,0,3,2]),(1,[3,0,1,2])),((0,[3,1,2,0]),(1,[1,0,3,2])),((0,[2,0,3,1]),(1,[3,1,2,0]))]),
  (11,[((1,[1,0,3,2]),(1,[3,1,0,2])),((0,[1,3,2,0]),(1,[3,1,0,2])),((0,[1,3,0,2]),(1,[3,1,0,2]))]),
  (11,[((0,[1,0,3,2]),(1,[3,0,1,2])),((1,[3,1,0,2]),(2,[1,3,2,0])),((0,[2,0,3,1]),(1,[3,1,2,0]))]),
  (11,[((1,[3,0,1,2]),(2,[1,0,3,2])),((0,[1,3,2,0]),(1,[3,0,1,2])),((0,[1,3,0,2]),(1,[3,0,1,2]))])]
def rows5 : List Row := [[],
  [([0,0,0,0,0],[(1,2)])],
  [([1,0,0,0,0],[(1,2)])],
  [([1,0,0,0,1],[(1,4),(2,4)])],
  [([1,0,0,1,1],[(1,3),(3,4)])],
  [([1,0,1,1,1],[(2,3)])],
  [([1,0,1,1,1],[(1,2)]),([1,0,1,1,1],[(2,3),(2,4)])]]
def rules5 : List Rule := [
  (2,[((0,[]),(0,[]))]),
  (2,[((0,[]),(0,[1,2,0,4,3]))]),
  (3,[((0,[]),(0,[4,1,0,3,2]))]),
  (4,[((0,[]),(0,[3,1,0,2,4]))]),
  (5,[((0,[]),(0,[2,0,1,3,4]))]),
  (1,[((0,[]),(0,[1,0,3,2,4]))]),
  (1,[((0,[]),(0,[1,0,2,4,3]))]),
  (2,[((0,[1,3,0,4,2]),(0,[2,3,0,4,1]))]),
  (3,[((0,[1,2,0,4,3]),(0,[4,2,0,3,1]))]),
  (4,[((0,[1,2,0,4,3]),(0,[3,2,0,1,4]))]),
  (6,[((0,[1,3,0,4,2]),(0,[2,0,1,3,4])),((0,[2,1,0,4,3]),(0,[3,0,1,4,2]))]),
  (1,[((0,[1,3,0,4,2]),(0,[2,0,4,3,1]))]),
  (1,[((0,[1,3,0,4,2]),(0,[2,0,3,4,1]))]),
  (4,[((0,[3,1,0,4,2]),(0,[4,1,0,3,2]))]),
  (5,[((0,[2,1,0,4,3]),(0,[3,1,0,2,4]))]),
  (1,[((0,[1,3,0,4,2]),(0,[2,0,1,3,4]))]),
  (2,[((0,[1,3,0,4,2]),(0,[2,1,3,0,4]))]),
  (2,[((0,[1,3,0,4,2]),(1,[2,1,0,4,3]))]),
  (1,[((0,[1,3,0,2,4]),(0,[2,4,0,1,3]))]),
  (2,[((0,[1,3,0,2,4]),(0,[2,4,1,0,3]))]),
  (3,[((0,[4,3,0,2,1]),(0,[2,1,3,0,4]))]),
  (3,[((0,[4,3,0,2,1]),(0,[2,1,0,4,3]))]),
  (3,[((0,[1,0,3,2,4]),(0,[4,2,1,0,3]))]),
  (4,[((0,[1,0,2,4,3]),(0,[3,1,2,0,4]))]),
  (4,[((0,[1,0,2,4,3]),(1,[3,1,0,4,2]))]),
  (5,[((0,[2,0,4,1,3]),(0,[3,1,4,0,2]))]),
  (5,[((0,[2,0,4,1,3]),(0,[3,1,0,4,2]))]),
  (5,[((0,[2,0,1,4,3]),(0,[3,1,0,4,2]))])]
end EquitableBranches
/-! ### 1. Moving the internal root to a cherry -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core

/-- Reverse the single edge from the old root to a child. -/
def turn {V : Type} (T : Core V) (x : V) (h : T.Child T.root x) : Core V where
  root := x
  up v := if v = x ∨ v = T.root then x else T.up v
  depth v := if v = x then 0 else if v = T.root then 1 else T.depth v + 2
  fixed := by simp
  decreases := by
    intro v nx
    by_cases e : v = T.root
    · simp [e,Ne.symm h.1]
    have d := T.decreases v e
    simp only [nx,e,false_or,if_false]
    split_ifs <;> omega

theorem turn_adj {V : Type} (T : Core V) (x : V) (h : T.Child T.root x) (u v : V) :
    (T.turn x h).Adj u v ↔ T.Adj u v := by
  have dir (a b : V) : (a ≠ x ∧ (T.turn x h).up a = b) →
      T.Adj a b := by
    rintro ⟨ne,rfl⟩
    by_cases old : a = T.root
    · subst a
      simpa [turn] using T.child_adj h
    simp only [turn,ne,old,false_or,if_false]
    exact Or.inl ⟨old,rfl⟩
  have back (a b : V) (e : a ≠ T.root) (up : T.up a = b) :
      (T.turn x h).Adj a b := by
    subst b
    by_cases eq : a = x
    · subst a
      rw [h.2]
      exact Or.inr ⟨Ne.symm h.1,by simp [turn]⟩
    exact Or.inl ⟨eq,by simp [turn,eq,e]⟩
  constructor
  · rintro (p|p)
    · exact dir _ _ p
    exact T.flip (dir _ _ p)
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact back _ _ a b
  exact (T.turn x h).flip (back _ _ a b)

theorem reroot {V : Type} (T : Core V)
    (v : V) : ∃ U : Core V, U.root = v ∧ ∀ x y, U.Adj x y ↔ T.Adj x y := by
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    by_cases root : v = T.root
    · exact ⟨T,root.symm,fun _ _ => Iff.rfl⟩
    obtain ⟨U,ru,adj⟩ := ih (T.up v) (T.decreases v root)
    have ev := (adj (T.up v) v).mpr (Or.inr ⟨root,rfl⟩)
    have h : U.Child U.root v := by
      rw [← ru] at ev
      exact ev.resolve_left (fun p => p.1 rfl)
    exact ⟨U.turn v h,rfl,fun a b => (U.turn_adj v h a b).trans (adj a b)⟩

theorem switch_convex {V : Type} {T U : Core V} (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
    {P : V → Prop} (h : U.Convex P) : T.Convex P := by
  refine T.joined_convex ?_
  intro x y p q
  have go {a b} (path : U.Within P a b) : T.Within P a b := by
    induction path with
    | stay pa => exact .stay pa
    | next _ e pb ih => exact .next ih ((adj _ _).mp e) pb
  exact go (U.convex_joined h p q)

theorem switch_attains {X V : Type} {T U : Core V} [Fintype X] (tip : X → V) {r k : ℕ}
    (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
    (h : Attains U tip r k) : Attains T tip r k := by
  obtain ⟨S,f,s,⟨R,valid⟩,unique⟩ := h
  let R' : Regions T (Fin k) S := ⟨R.has,fun i t => switch_convex adj (R.convex i t),
    fun _ _ _ _ a b => R.unique a b⟩
  refine ⟨S,f,s,⟨R',valid⟩,?_⟩
  intro W iW B g b d
  obtain ⟨e,h₁,h₂⟩ := unique W B g b d
  exact ⟨e,fun x y => (adj _ _).symm.trans (h₁ x y),h₂⟩

theorem orient {X V : Type} {T : Core V} [Fintype X] [Fintype V] {tip : X → V}
    (b : T.Binary tip) (hn : 4 ≤ Fintype.card X) :
    ∃ U : Core V, (∀ x y, U.Adj x y ↔ T.Adj x y) ∧ U.Binary tip ∧
      ∃ z, U.kids U.root = {z} := by
  obtain ⟨v,_,mx⟩ := exists_max_image univ T.depth (show (univ : Finset V).Nonempty from
    ⟨T.root,mem_univ _⟩)
  have no {y} (e : T.Child v y) : False := (mx y (mem_univ y)).not_gt (T.child_step e)
  have nr : v ≠ T.root := by
    intro r
    have all : (univ : Finset V) ⊆ {v} := by
      intro y hy
      apply mem_singleton.mpr
      by_contra ne
      exact T.step (Ne.symm ne) (mx y hy) r
    have h := card_le_card all
    rw [card_univ,card_singleton] at h
    have size := T.binary_size b
    omega
  obtain ⟨U,root,adj⟩ := T.reroot v
  refine ⟨U,adj,?_,T.up v,?_⟩
  · intro y
    have eq : U.Adj y = T.Adj y := funext (fun z => propext (adj y z))
    unfold degree
    simp only [eq]
    exact b y
  ext z
  rw [U.kids_iff,mem_singleton]
  constructor
  · intro e
    have ed := (adj _ _).mp (U.child_adj e)
    rw [root] at ed
    exact (ed.resolve_right no).2.symm
  rintro rfl
  have ed := (adj U.root (T.up v)).mpr (by rw [root]; exact Or.inl ⟨nr,rfl⟩)
  exact ed.resolve_left (fun p => p.1 rfl)

end Core
end
end SempleSteel

/-! ### 2. A fork with zero, one or two internal children -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core

def branch {V : Type} (T : Core V) [Fintype V] : Option V → Finset V
  | none => ∅
  | some x => univ.filter (T.Below x)

@[simp] theorem branch_some {V : Type} (T : Core V) [Fintype V]
    {x y : V} : y ∈ T.branch (some x) ↔ T.Below x y := by
  simp [branch]

theorem under {V : Type} (T : Core V) {x y : V} (xy : T.Below x y) : T.depth x ≤ T.depth y := by
  induction xy with
  | here => exact le_rfl
  | down _ p ih => exact ih.trans (T.child_step p).le

theorem child_under {V : Type} (T : Core V) {v x y : V} (e : T.Child v x) (p : T.Below x y) :
    T.Below v y := by
  induction p with
  | here => exact .down .here e
  | down _ h ih => exact .down ih h

theorem first_child {V : Type} (T : Core V) {x y : V} (p : T.Below x y) :
    y = x ∨ ∃ z, T.Child x z ∧ T.Below z y := by
  induction p with
  | here => exact Or.inl rfl
  | @down u w _ e ih =>
    right
    rcases ih with rfl | ⟨z,h,b⟩
    · exact ⟨w,e,.here⟩
    exact ⟨z,h,.down b e⟩

theorem siblings_apart {V : Type} (T : Core V) {v x y z : V} (a : T.Child v x) (b : T.Child v y)
    (hx : T.Below x z) (hy : T.Below y z) : x = y := by
  induction hx with
  | here =>
    cases hy with
    | here => rfl
    | down before e =>
      have h := (T.child_step b).trans_le (T.under before)
      rw [← e.2, a.2] at h
      exact False.elim h.false
  | down _ e ih =>
    cases hy with
    | here =>
      have h := (T.child_step a).trans_le (T.under ‹T.Below x _›)
      rw [← e.2,b.2] at h
      exact False.elim h.false
    | down prev f =>
      have eq := f.2.symm.trans e.2
      exact ih (eq ▸ prev)

theorem from_root {V : Type} (T : Core V) (y : V) : T.Below T.root y := by
  induction y using WellFounded.induction (measure T.depth).wf with
  | h y ih =>
    by_cases nr : y = T.root
    · subst y; exact .here
    exact .down (ih _ (T.decreases _ nr)) ⟨nr,rfl⟩

theorem single_branch {V : Type} (T : Core V) [Fintype V] {z : V} (kids : T.kids T.root = {z}) :
    T.branch (some z) = univ.erase T.root := by
  have h : T.Child T.root z := T.kids_iff.mp (by rw [kids]; simp)
  ext y
  rw [branch_some,mem_erase]
  constructor
  · intro b
    exact ⟨fun eq => (T.child_step h).not_ge (eq ▸ T.under b),mem_univ _⟩
  rintro ⟨ne,_⟩
  obtain ⟨c,e,p⟩ := (T.first_child (T.from_root y)).resolve_left ne
  have m := T.kids_iff.mpr e
  rw [kids,mem_singleton] at m
  exact m ▸ p

/-- A missing internal child is a labelled pendant edge. -/
structure Fork {V : Type} (T : Core V) (v : V) (l r : Option V) : Prop where
  ids : ∀ y, T.Child v y ↔ l = some y ∨ r = some y
  sep : ∀ y, l = some y → r ≠ some y

theorem Fork.swap {V : Type} {T : Core V} {v : V} {l r : Option V} (h : T.Fork v l r) : T.Fork v r l :=
  ⟨fun y => (h.ids y).trans or_comm, fun _ h₁ h₂ => h.sep _ h₂ h₁⟩

theorem Fork.fresh {V : Type} {T : Core V} [Fintype V] {v : V} {l r : Option V}
    (h : T.Fork v l r) : v ∉ T.branch l := by
  cases l with
  | none => simp [branch]
  | some x =>
    intro p
    exact (T.child_step ((h.ids x).mpr (.inl rfl))).not_ge (T.under (T.branch_some.mp p))

theorem Fork.apart {V : Type} {T : Core V} [Fintype V] {v : V} {l r : Option V}
    (h : T.Fork v l r) : Disjoint (T.branch l) (T.branch r) := by
  cases l with
  | none => simp [branch]
  | some x =>
    cases r with
    | none => simp [branch]
    | some y =>
      rw [Finset.disjoint_left]
      intro z p q
      have eq := T.siblings_apart ((h.ids x).mpr (.inl rfl)) ((h.ids y).mpr (.inr rfl))
        (T.branch_some.mp p) (T.branch_some.mp q)
      exact h.sep x rfl (congrArg some eq.symm)

theorem Fork.union {V : Type} {T : Core V} [Fintype V] {v : V} {l r : Option V} (h : T.Fork v l r) :
    T.branch (some v) = insert v (T.branch l ∪ T.branch r) := by
  ext y
  rw [branch_some,mem_insert,mem_union]
  constructor
  · intro p
    rcases T.first_child p with e|⟨z,e,q⟩
    · exact .inl e
    right
    rcases (h.ids _).mp e with f|f
    · rw [f]; exact .inl (T.branch_some.mpr q)
    rw [f]; exact .inr (T.branch_some.mpr q)
  rintro (rfl|a|a)
  · exact .here
  · cases l with
    | none => simp [branch] at a
    | some x => exact T.child_under ((h.ids x).mpr (.inl rfl)) (T.branch_some.mp a)
  cases r with
  | none => simp [branch] at a
  | some x => exact T.child_under ((h.ids x).mpr (.inr rfl)) (T.branch_some.mp a)

theorem Fork.anchor {X V : Type} {T : Core V} [Fintype V] {v : V} {l r : Option V} [Fintype X] {tip : X → V}
    (h : T.Fork v l r) (bin : T.Binary tip) (empty : l = none) :
    ∃ a, tip a = v := by
  have one : (T.kids v).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    have e := (h.ids x).mp (T.kids_iff.mp hx)
    have f := (h.ids y).mp (T.kids_iff.mp hy)
    simp only [empty,reduceCtorEq,false_or] at e f
    exact Option.some.inj (e.symm.trans f)
  have incl : univ.filter (T.Adj v) ⊆ insert (T.up v) (T.kids v) := by
    intro y m
    rcases (mem_filter.mp m).2 with e|e
    · exact mem_insert.mpr (.inl e.2.symm)
    exact mem_insert.mpr (.inr (T.kids_iff.mpr e))
  have le := (card_le_card incl).trans (card_insert_le _ _)
  have b := bin v
  unfold degree at b
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter (fun l => tip l = v)).card by omega)
  exact ⟨a,(mem_filter.mp ha).2⟩

theorem fork_exists {X V : Type} {T : Core V} [Fintype V] {v : V} [Fintype X] {tip : X → V}
    (bin : T.Binary tip) (nr : v ≠ T.root) : ∃ a b, T.Fork v a b := by
  have le := T.kids_below bin v nr
  rcases (T.kids v).eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨none,none,fun y => by rw [← T.kids_iff,e]; simp,by simp⟩
  have size := card_erase_add_one hx
  by_cases emp : (T.kids v).erase x = ∅
  · have e := insert_erase hx
    rw [emp] at e
    exact ⟨some x,none,fun y => by rw [← T.kids_iff,← e]; simp [eq_comm],by simp⟩
  have eq : ((T.kids v).erase x).card = 1 := by
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp eq
  have e := insert_erase hx
  rw [hy] at e
  have ne : y ≠ x := (mem_erase.mp (show y ∈ (T.kids v).erase x by rw [hy]; simp)).1
  exact ⟨some x,some y,fun z => by rw [← T.kids_iff,← e]; simp [eq_comm],
    fun z p q => ne ((Option.some.inj q).trans (Option.some.inj p).symm)⟩

end Core
end
end SempleSteel

/-! ### 3. Local reconstruction messages -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert

abbrev Bag (C : Type) := C → C → Prop

def Done {C : Type} (F : Bag C) := ∀ i j, F i j
def Shared {C : Type} (p : C) (F : Bag C) := ∀ i j, i ≠ p → j ≠ p → F i j

structure Laws {C : Type} (F : Bag C) : Prop where
  refl : ∀ i, F i i
  symm : ∀ {i j}, F i j → F j i

structure Link {C : Type} (a : C) (F G : Bag C) : Prop where
  same : ∀ i j, i ≠ a → j ≠ a → (F i j ↔ G i j)
  bridge : ∀ i j, i ≠ a → j ≠ a → F a i → F a j → G a i → G a j → F i j

/-- A stem colour when nonempty, residual loads, and pairs not guaranteed
by the upwards proof. All three refer to the same palette. -/
structure Sig (C : Type) where
  stem : Option C
  load : C → ℕ
  hole : Bag C

def blank (C : Type) : Sig C := ⟨none,fun _ => 0,fun _ _ => False⟩

def Gives {C : Type} (M : Bag C) (p : C) (G : Bag C) :=
  (∀ i j, ¬M i j → G i j) ∧ (Shared p G → Done G)

def Sees {C : Type} (s : Sig C) (F : Bag C) : Prop :=
  match s.stem with
  | none => Done F
  | some a => ∃ G, Link a F G ∧ Gives s.hole a G

structure Join {C : Type} (a b w : Sig C) (p : C) : Prop where
  top : w.stem = some p
  left : a.stem ≠ some p
  right : b.stem ≠ some p
  diff : ∀ i, a.stem = some i → b.stem ≠ some i
  count : ∃ d : ℕ, ∀ i, a.load i + b.load i + (if i = p then 1 else 0) = w.load i + d
  forces : ∀ F, Laws F → Sees a F → Sees b F → Gives w.hole p F

def pull {C : Type} (s : C ≃ C) (F : Bag C) : Bag C := fun i j => F (s i) (s j)

def rename {C : Type} (s : C ≃ C) (a : Sig C) : Sig C :=
  ⟨a.stem.map s, fun i => a.load (s.symm i), pull s.symm a.hole⟩

theorem see_pull {C : Type} {a : Sig C} {F : Bag C}
    (s : C ≃ C) (h : Sees (rename s a) F) : Sees a (pull s F) := by
  unfold Sees at *
  simp only [rename] at h
  cases e : a.stem with
  | none =>
    rw [e] at h
    exact fun i j => (show Done F from h) (s i) (s j)
  | some x =>
    rw [e] at h
    change ∃ G, Link (s x) F G ∧ Gives (pull s.symm a.hole) (s x) G at h
    obtain ⟨G,l,r,t⟩ := h
    refine ⟨pull s G,⟨?_,?_⟩,?_,?_⟩
    · intro i j ix jx
      exact l.same _ _ (s.injective.ne ix) (s.injective.ne jx)
    · intro i j ix jx
      exact l.bridge _ _ (s.injective.ne ix) (s.injective.ne jx)
    · intro i j m
      exact r _ _ (by simpa [pull] using m)
    intro h' i j
    refine t ?_ (s i) (s j)
    intro u v un vn
    have q := h' (s.symm u) (s.symm v) (by simpa using s.symm.injective.ne un)
      (by simpa using s.symm.injective.ne vn)
    simpa [pull] using q

theorem Join.renameAll {C : Type} {a b w : Sig C} {p : C} (r : Join a b w p) (s : C ≃ C) :
    Join (rename s a) (rename s b) (rename s w) (s p) := by
  have aux (x : Option C) (y : C) : x.map s = some y ↔ x = some (s.symm y) := by
    cases x <;> simp [Equiv.eq_symm_apply]
  refine ⟨by simp [rename,r.top],?_,?_,?_,?_,?_⟩
  · simpa [rename,aux] using r.left
  · simpa [rename,aux] using r.right
  · intro i e f
    exact r.diff _ ((aux _ _).mp e) ((aux _ _).mp f)
  · obtain ⟨d,hd⟩ := r.count
    exact ⟨d,fun i => by simpa [rename,Equiv.symm_apply_eq] using hd (s.symm i)⟩
  intro G g x y
  have laws : Laws (pull s G) := ⟨fun i => g.refl _,fun h => g.symm h⟩
  obtain ⟨v,z⟩ := r.forces _ laws (see_pull s x) (see_pull s y)
  constructor
  · intro i j m
    simpa [pull] using v (s.symm i) (s.symm j) m
  intro sh i j
  have d : Shared p (pull s G) :=
    fun u v u₁ v₁ => sh _ _ (s.injective.ne u₁) (s.injective.ne v₁)
  simpa [pull] using z d (s.symm i) (s.symm j)

theorem Join.swap {C : Type} {a b w : Sig C} {p : C} (r : Join a b w p) : Join b a w p := by
  obtain ⟨d,h⟩ := r.count
  exact ⟨r.top,r.right,r.left,fun i hb ha => r.diff i ha hb,
    ⟨d,fun i => by rw [Nat.add_comm (b.load i)]; exact h i⟩,
    fun F l y x => r.forces F l x y⟩

end Cert
end
end SempleSteel

/-! ### 4. Realising a message on a branch -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert

structure Model {C : Type} {X V : Type} (T : Core V) (tip : X → V) (d : V → C)
    (F : V → Bag C) : Prop where
  laws : ∀ v, Laws (F v)
  leaf : ∀ l, Done (F (tip l))
  edge : ∀ ⦃v y⦄, T.Child v y → Link (d y) (F v) (F y)

def Local {C : Type} {V : Type} (T : Core V) (d : V → C) (x : V) :=
  ∀ y z, T.Adj x y → T.Adj x z → d (T.owner x y) = d (T.owner x z) → y = z

/-- Once these colours have been fixed on this branch, both passes of
the proof work for any extension of the colouring to the rest of the tree. -/
structure Valid {C X V : Type} [Fintype V] (T : Core V) (tip : X → V) (l : Option V) (a : Sig C)
    (d : V → C) : Prop where
  top : a.stem = l.map d
  proper : ∀ x ∈ T.branch l, Local T d x
  passes : ∀ F, Model T tip d F → ∀ y, l = some y →
    (∀ i j, ¬a.hole i j → F y i j) ∧
    (Shared (d y) (F y) → ∀ x ∈ T.branch l, Done (F x))

def Real {C X V : Type} [Fintype V] (T : Core V) (tip : X → V) (l : Option V) (a : Sig C) : Prop :=
  ∃ (f : V → C) (n : ℕ),
    (∀ i, ((T.branch l).filter (fun z => f z = i)).card = a.load i + n) ∧
    ∀ d, (∀ x ∈ T.branch l, d x = f x) → Valid T tip l a d

theorem Real.leaf {C X V : Type} {T : Core V} {tip : X → V} [Fintype V]
    [Nonempty C] : Real T tip none (blank C) := by
  obtain ⟨i⟩ := ‹Nonempty C›
  refine ⟨fun _ => i,0,by simp [Core.branch,blank],fun d _ => ⟨rfl,?_,?_⟩⟩
  · simp [Core.branch]
  intro F _ y e
  contradiction

theorem Valid.seen {C X V : Type} {T : Core V} {tip : X → V} {c : V → C} {v : V} {l r : Option V} {a : Sig C} [Fintype V]
    [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
    (e : Valid T tip l a c) {F} (m : Model T tip c F) : Sees a (F v) := by
  unfold Sees
  rw [e.top]
  cases l with
  | none =>
    obtain ⟨x,hx⟩ := h.anchor bin rfl
    exact hx ▸ m.leaf x
  | some y =>
    obtain ⟨base,finish⟩ := e.passes F m y rfl
    exact ⟨F y, m.edge ((h.ids y).mpr (.inl rfl)),base,
      fun sh => finish sh y (T.branch_some.mpr .here)⟩

theorem Valid.finish {C X V : Type} {T : Core V} {tip : X → V} {c : V → C} {v : V} {l r : Option V} {a : Sig C} [Fintype V]
    (h : T.Fork v l r) (e : Valid T tip l a c) {F}
    (m : Model T tip c F) (d : Done (F v)) : ∀ x ∈ T.branch l, Done (F x) := by
  cases l with
  | none => simp [Core.branch]
  | some y =>
    have link := m.edge ((h.ids y).mpr (.inl rfl))
    exact (e.passes F m y rfl).2 (fun i j a b => (link.same i j a b).mp (d _ _))

theorem Valid.join {C X V : Type} {T : Core V} {tip : X → V} {c : V → C} {v : V} {l r : Option V} {a b w : Sig C} {p : C} [Fintype V]
    [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
    (rule : Join a b w p) (L : Valid T tip l a c) (R : Valid T tip r b c)
    (cv : c v = p) : Valid T tip (some v) w c := by
  have avoid (z : V) (e : T.Child v z) : c z ≠ c v := by
    intro eq
    rcases (h.ids z).mp e with f|f
    · exact rule.left (by rw [L.top,f,Option.map_some,eq,cv])
    exact rule.right (by rw [R.top,f,Option.map_some,eq,cv])
  have sep (x y : V) (u : T.Child v x) (t : T.Child v y) (eq : c x = c y) :
      x = y := by
    rcases (h.ids _).mp u with i|i <;> rcases (h.ids _).mp t with j|j
    · exact Option.some.inj (i.symm.trans j)
    · exact False.elim (rule.diff (c y) (by rw [L.top,i,Option.map_some,eq]) (by rw [R.top,j];rfl))
    · exact False.elim (rule.diff (c y) (by rw [L.top,j];rfl) (by rw [R.top,i,Option.map_some,eq]))
    exact Option.some.inj (i.symm.trans j)
  have localV : Local T c v := by
    intro x y u t eq
    rcases u with ⟨nr,rfl⟩|u <;> rcases t with ⟨nr',ey⟩|t
    · exact ey
    · rw [T.owner_child nr,T.owner_down t] at eq
      exact False.elim (avoid _ t eq.symm)
    · rw [← ey,T.owner_down u,T.owner_child nr'] at eq
      exact False.elim (avoid _ u eq)
    rw [T.owner_down u,T.owner_down t] at eq
    exact sep _ _ u t eq
  refine ⟨by rw [rule.top,Option.map_some,cv],?_,?_⟩
  · intro x hx
    rw [h.union,mem_insert,mem_union] at hx
    rcases hx with rfl|e|e
    · exact localV
    · exact L.proper _ e
    exact R.proper _ e
  intro F m y eq
  have ve := Option.some.inj eq
  subst y
  obtain ⟨base,all⟩ := rule.forces _ (m.laws v) (L.seen bin h m) (R.seen bin h.swap m)
  refine ⟨base,?_⟩
  rw [cv]
  intro sh x hx
  rw [h.union,mem_insert,mem_union] at hx
  have full := all sh
  rcases hx with rfl|e|e
  · exact full
  · exact L.finish h m full _ e
  exact R.finish h.swap m full _ e

theorem Real.join {C X V : Type} {T : Core V} {tip : X → V} {v : V} {l r : Option V} {a b w : Sig C} {p : C} [Fintype V]
    [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
    (rule : Join a b w p) (L : Real T tip l a) (R : Real T tip r b) :
    Real T tip (some v) w := by
  obtain ⟨f,n,fl,lf⟩ := L
  obtain ⟨g,m,gl,rg⟩ := R
  obtain ⟨k,load⟩ := rule.count
  let d := fun x => if x = v then p else if x ∈ T.branch l then f x else g x
  have left (x) (e : x ∈ T.branch l) : d x = f x := by
    have n : x ≠ v := fun eq => h.fresh (eq ▸ e)
    simp [d,n,e]
  have right (x) (e : x ∈ T.branch r) : d x = g x := by
    have n : x ≠ v := fun eq => h.swap.fresh (eq ▸ e)
    have ne : x ∉ T.branch l := fun t => disjoint_left.mp h.apart t e
    simp [d,n,ne]
  have dv : d v = p := if_pos rfl
  refine ⟨d,k+n+m,?_,?_⟩
  · intro i
    have eqL : (T.branch l).filter (fun z => d z = i) =
        (T.branch l).filter (fun z => f z = i) :=
      filter_congr (fun z e => by rw [left z e])
    have eqR : (T.branch r).filter (fun z => d z = i) =
        (T.branch r).filter (fun z => g z = i) :=
      filter_congr (fun z e => by rw [right z e])
    have fresh : v ∉ T.branch l ∪ T.branch r := by simp [h.fresh,h.swap.fresh]
    have card : ((T.branch l ∪ T.branch r).filter (fun z => d z = i)).card =
        (a.load i + n) + (b.load i + m) := by
      rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _)
        (filter_subset _ _) h.apart),eqL,eqR,fl,gl]
    rw [h.union,filter_insert,dv]
    have count := load i
    by_cases e : p = i
    · rw [if_pos e,card_insert_of_notMem (fun hx => fresh (mem_filter.mp hx).1)]
      rw [if_pos e.symm] at count
      omega
    rw [if_neg e]
    rw [if_neg (Ne.symm e)] at count
    omega
  intro d' same
  rw [h.union] at same
  apply Valid.join bin h rule
  · exact lf _ (fun x e => (same _ (mem_insert.mpr (.inr (mem_union.mpr (.inl e))))).trans (left _ e))
  · exact rg _ (fun x e => (same _ (mem_insert.mpr (.inr (mem_union.mpr (.inr e))))).trans (right _ e))
  exact (same _ (mem_insert_self _ _)).trans dv

end Cert
end
end SempleSteel

/-! ### 5. Soundness of a closed collection of rows -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert

/-- A row consists of alternative signatures, each achievable. -/
abbrev Row (C : Type) := Sig C → Prop

def Makes {C : Type} (A B : Row C) (w : Sig C) : Prop :=
  ∃ a b, A a ∧ B b ∧ ∃ (s t : C ≃ C) (p : C), Join (rename s a) (rename t b) w p

structure Book (C : Type) where
  rows : Row C → Prop
  leaf : rows (fun a => a = blank C)
  balanced : ∀ A, rows A → ∃ w, A w ∧ ∀ i, w.load i ≤ 1
  combine : ∀ A B, rows A → rows B → ∃ D, rows D ∧ ∀ w, D w → Makes A B w

theorem rename_twice {C : Type} (s t : C ≃ C) (a : Sig C) :
    rename s (rename t a) = rename (t.trans s) a := by
  unfold rename
  simp only [Option.map_map]
  rfl

theorem assign {C X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X] [Nonempty C]
    (bin : T.Binary tip) (book : Book C) (o : Option V)
    (nr : ∀ v, o = some v → v ≠ T.root) :
    ∃ A, book.rows A ∧ ∀ a, A a → ∀ s, Real T tip o (rename s a) := by
  let P := fun (l : Option V) =>
    ∃ A, book.rows A ∧ ∀ a, A a → ∀ s, Real T tip l (rename s a)
  have empty : P none := by
    refine ⟨_,book.leaf,?_⟩
    rintro _ rfl s
    exact Real.leaf
  have all : ∀ v, v ≠ T.root → P (some v) := by
    apply T.below
    intro v ih ne
    obtain ⟨l,r,h⟩ := Core.fork_exists bin ne
    have child (u : Option V) (sub : ∀ y, u = some y → T.Child v y) : P u := by
      cases u with
      | none => exact empty
      | some y => exact ih y (sub _ rfl) (sub _ rfl).1
    obtain ⟨A,Aok,L⟩ := child l (fun y e => (h.ids y).mpr (.inl e))
    obtain ⟨B,Bok,R⟩ := child r (fun y e => (h.ids y).mpr (.inr e))
    obtain ⟨D,Dok,doit⟩ := book.combine _ _ Aok Bok
    refine ⟨D,Dok,?_⟩
    intro w hw s
    obtain ⟨a,b,ha,hb,f,g,p,J⟩ := doit w hw
    have jr := J.renameAll s
    rw [rename_twice,rename_twice] at jr
    exact Real.join bin h jr (L a ha _) (R b hb _)
  cases o with
  | none => exact empty
  | some y => exact all y (nr _ rfl)

theorem actual {C X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X]
    {W : Type} [Fintype W] {U : Core W} {c : V → C}
    (pr : T.Proper c) (R : Regions U C V) {t : X → W} (bin : T.Binary tip)
    (resp : Respects (T.cuts c pr) R tip t) :
    Model T tip c (Fact (T.cuts c pr) R) := by
  constructor
  · intro v
    constructor
    · intro i
      let D := T.cuts c pr
      have size := D.state_size tip bin v i
      obtain ⟨l,h⟩ := card_pos.mp (by exact lt_of_lt_of_le (by decide : 0 < 2) size)
      have e : D.value (tip l) i = D.value v i := (mem_filter.mp h).2
      have m : R.has i (D.value v i) (t l) := e ▸ (resp l i : R.has i (D.value (tip l) i) (t l))
      exact ⟨t l,m,m⟩
    rintro i j ⟨w,p,q⟩
    exact ⟨w,q,p⟩
  · exact fun l => full_at_tip _ R resp l
  intro x y h
  refine ⟨fun i j a b => transfer _ R (Core.across pr h a) (Core.across pr h b),?_⟩
  exact fun i j a b => inferPair _ _ (Core.down_change pr h)
    (Core.across pr h a) (Core.across pr h b)

theorem single_root {C X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X]
    {z : V} (kids : T.kids T.root = {z}) (bin : T.Binary tip) :
    (∃ l, tip l = T.root) ∧ ∀ c : V → C, Local T c T.root := by
  have fork : T.Fork T.root none (some z) := by
    constructor
    · intro y
      rw [← T.kids_iff,kids]
      simp [eq_comm]
    simp
  have unique (y : V) (a : T.Adj T.root y) : y = z := by
    have h := T.kids_iff.mpr (show T.Child T.root y from a.resolve_left (fun q => q.1 rfl))
    rw [kids,mem_singleton] at h
    exact h
  exact ⟨fork.anchor bin rfl,fun _ x y p q _ => (unique _ p).trans (unique _ q).symm⟩

theorem rooted_model {C X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X] [Nonempty C]
    (book : Book C) (bin : T.Binary tip) {z : V}
    (kids : T.kids T.root = {z}) :
    ∃ c : V → C, T.Proper c ∧ T.Equitable c ∧
      ∀ F, Model T tip c F → ∀ v, Done (F v) := by
  obtain ⟨⟨l,hl⟩,localR⟩ := single_root (C := C) kids bin
  have child : T.Child T.root z := T.kids_iff.mp (by rw [kids]; simp)
  obtain ⟨A,ok,build⟩ := assign bin book (some z)
    (fun v e => (Option.some.inj e) ▸ child.1)
  obtain ⟨w,hw,light⟩ := book.balanced _ ok
  obtain ⟨c,n,counts,g⟩ := build w hw (Equiv.refl C)
  have val := g c (fun _ _ => rfl)
  have pr : T.Proper c := by
    intro x y a
    by_cases e : x = T.root
    · subst x; exact localR c y a
    exact val.proper x (by rw [T.single_branch kids]; simp [e]) y a
  refine ⟨c,pr,?_,?_⟩
  · rw [T.single_branch kids] at counts
    have count (i) : T.load c i = w.load i + n := counts i
    intro i j
    rw [count,count]
    have := light i
    omega
  intro F m
  have root : Done (F T.root) := hl ▸ m.leaf l
  have sh : Shared (c z) (F z) :=
    fun i j a b => ((m.edge child).same i j a b).mp (root i j)
  intro x
  by_cases e : x = T.root
  · subst x; exact root
  exact (val.passes _ m z rfl).2 sh x (by rw [T.single_branch kids]; simp [e])

theorem rooted {C X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X] [Nonempty C] [Fintype C]
    (book : Book C) (bin : T.Binary tip) {z : V}
    (kids : T.kids T.root = {z}) :
    ∃ (c : V → C) (pr : T.Proper c),
      T.Equitable c ∧ Defines T tip ((T.cuts c pr).chars tip) := by
  obtain ⟨c,pr,bal,force⟩ := rooted_model book bin kids
  refine ⟨c,pr,bal,Cuts.defines_of_full _ _ bin ?_⟩
  intro W iW U t R h
  exact force _ (actual pr R bin h)

theorem book_attains {X V : Type} {T : Core V} {tip : X → V} [Fintype V] [Fintype X]
    {k r : ℕ} (book : Book (Fin k)) (pos : 0 < k)
    (hr : 2 ≤ r) (bin : T.Binary tip) (n : 4 ≤ Fintype.card X)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) : Attains T tip r k := by
  have : NeZero k := ⟨Nat.ne_of_gt pos⟩
  obtain ⟨U,adj,ub,z,hz⟩ := Core.orient bin n
  have size := U.binary_size ub
  obtain ⟨c,pr,balanced,d⟩ := rooted book ub hz
  refine Core.switch_attains tip adj ⟨V,(U.cuts c pr).chars tip,?_,d⟩
  intro i
  exact (U.state_bound c pr tip i).trans (U.load_bound c (by omega) balanced
    (by rw [Fintype.card_fin]; omega) i)

end Cert
end
end SempleSteel

/-! ### 6. Propagation of intersection facts -/

namespace SempleSteel.Cert
namespace Check
abbrev K (k : ℕ) := Fin k

/-- A Boolean interface to a semantic signature. -/
structure Code (k : ℕ) where
  stem : Option (K k)
  mass : K k → ℕ
  hole : K k → K k → Bool

def decode {k : ℕ} (a : Code k) : Sig (K k) := ⟨a.stem,a.mass,fun i j => a.hole i j = true⟩

abbrev Missing (k : ℕ) := List (K k × K k)

def Covers {k : ℕ} (F : Bag (K k)) (m : Missing k) : Prop :=
  ∀ i j, (i,j) ∉ m → F i j

def shared {k : ℕ} (a : K k) (ij : K k × K k) : Bool :=
  ij.1 != a && ij.2 != a

def initial {k : ℕ} (a b : Code k) (x y : K k) : Missing k :=
  ((List.finRange k).flatMap (fun i => (List.finRange k).map (fun j => (i,j)))).filter
    (fun e => (!shared x e || a.hole e.1 e.2) && (!shared y e || b.hole e.1 e.2))

def infer {k : ℕ} (a : Code k) (x : K k) (m : Missing k) (e : K k × K k) : Bool :=
  shared x e && !m.contains (x,e.1) && !m.contains (x,e.2) &&
    (m.all (fun d => !shared x d) || (!a.hole x e.1 && !a.hole x e.2))

def close {k : ℕ} (a b : Code k) (x y : K k) : ℕ → Missing k → Missing k
  | 0,m => m
  | n+1,m =>
    let t := m.filter fun e => !(infer a x m e || infer b y m e)
    if t.length = m.length then m else close a b x y n t

def CheckFacts {k : ℕ} (a b w : Code k) (p : K k) : Bool :=
  match a.stem, b.stem with
  | some x, some y =>
    let m := initial a b x y
    (close a b x y 6 m).all (fun e => w.hole e.1 e.2) &&
      (close a b x y 6 (m.filter (fun e => !shared p e))).isEmpty
  | _,_ => true

theorem can_read {k : ℕ} {F : Bag (K k)} {a : Code k} {x : K k}
    (h : Sees (decode a) F) (e : a.stem = some x) :
    ∃ G, Link x F G ∧ Gives (decode a).hole x G := by
  unfold Sees decode at h
  simp only [e] at h
  exact h

theorem first {k : ℕ} {F : Bag (K k)} {a : Code k} {x : K k}
    (sa : Sees (decode a) F) (ea : a.stem = some x)
    {i j} (bad : ¬F i j) : (!shared x (i,j) || a.hole i j) = true := by
  obtain ⟨G,L,h,_⟩ := can_read sa ea
  by_contra no
  simp [shared] at no
  exact bad ((L.same i j no.1.1 no.1.2).mpr (h _ _ (by simp [decode,no.2])))

theorem start {k : ℕ} {F : Bag (K k)} {a b : Code k} {x y : K k}
    (sa : Sees (decode a) F) (sb : Sees (decode b) F)
    (ea : a.stem = some x) (eb : b.stem = some y) : Covers F (initial a b x y) := by
  intro i j absent
  by_contra bad
  apply absent
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_finRange _,rfl⟩⟩, Bool.and_eq_true_iff.mpr ⟨first sa ea bad,first sb eb bad⟩⟩

theorem derive {k : ℕ} {F : Bag (K k)} {a : Code k} {x : K k} {m : Missing k}
    (sa : Sees (decode a) F) (ea : a.stem = some x)
    (ok : Covers F m) (i j) (e : infer a x m (i,j) = true) : F i j := by
  obtain ⟨G,L,h,complete⟩ := can_read sa ea
  simp only [infer, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    Bool.eq_false_iff] at e
  obtain ⟨⟨⟨free,xi⟩,xj⟩,other⟩ := e
  simp [shared] at free
  apply L.bridge _ _ free.1 free.2 (ok _ _ (fun g => xi (List.contains_iff_mem.mpr g)))
    (ok _ _ (fun g => xj (List.contains_iff_mem.mpr g)))
  all_goals
    rcases other with input|⟨hi,hj⟩
    · apply complete
      intro u v nu nv
      apply (L.same u v nu nv).mp
      apply ok
      intro m'
      have nope := List.all_eq_true.mp input _ m'
      simp [shared,nu,nv] at nope
    · apply h
      simp [decode,hi,hj]

theorem steps {k : ℕ} {F : Bag (K k)} {a b : Code k} {x y : K k} {m : Missing k}
    (sa : Sees (decode a) F) (sb : Sees (decode b) F)
    (ea : a.stem = some x) (eb : b.stem = some y) (n : ℕ)
    (ok : Covers F m) : Covers F (close a b x y n m) := by
  induction n generalizing m with
  | zero => exact ok
  | succ n ih =>
    rw [close]
    split
    · exact ok
    apply ih
    intro i j absent
    by_cases e : (i,j) ∈ m
    · have imp : (infer a x m (i,j) || infer b y m (i,j)) = true := by
        by_contra bad
        exact absent (List.mem_filter.mpr ⟨e,by simpa using bad⟩)
      rcases Bool.or_eq_true_iff.mp imp with l|r
      · exact derive sa ea ok _ _ l
      exact derive sb eb ok _ _ r
    exact ok _ _ e

theorem facts {k : ℕ} {F : Bag (K k)} {a b w : Code k} {p : K k} (test : CheckFacts a b w p = true)
    (sa : Sees (decode a) F) (sb : Sees (decode b) F) : Gives (decode w).hole p F := by
  cases ea : a.stem with
  | none =>
    simp only [Sees,decode,ea] at sa
    exact ⟨fun i j _ => sa i j, fun _ => sa⟩
  | some x =>
    cases eb : b.stem with
    | none =>
      simp only [Sees,decode,eb] at sb
      exact ⟨fun i j _ => sb i j, fun _ => sb⟩
    | some y =>
      simp only [CheckFacts,ea,eb,Bool.and_eq_true,List.isEmpty_iff] at test
      have init := start sa sb ea eb
      constructor
      · intro i j base
        apply steps sa sb ea eb 6 init
        exact fun q => base (List.all_eq_true.mp test.1 _ q)
      intro sh i j
      have down : Covers F ((initial a b x y).filter (fun e => !shared p e)) := by
        intro u v h
        by_cases m : (u,v) ∈ initial a b x y
        · simp [m,shared] at h
          exact sh u v h.1 h.2
        exact init _ _ m
      apply steps sa sb ea eb 6 down
      rw [test.2]
      simp

end Check
end SempleSteel.Cert

/-! ### 7. From Boolean tests to branch messages -/

namespace SempleSteel.Cert
namespace Check

abbrev Pair := ℕ × ℕ
abbrev Profile := List ℕ × List Pair
abbrev RowData := List Profile
abbrev Choice := ℕ × List ℕ
abbrev Rule := ℕ × List (Choice × Choice)

def sync {α β : Type} (P : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs,y::ys => P x y && sync P xs ys

theorem sync_sound {α β : Type} {P : α → β → Bool}
    {xs : List α} {ys : List β} (ok : sync P xs ys = true) {x} (h : x ∈ xs) :
    ∃ y, P x y = true := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons a l ih =>
    cases ys with
    | nil => simp [sync] at ok
    | cons b r =>
      rw [sync,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp h with e|m
      · exact ⟨b,e.symm ▸ ok.1⟩
      exact ih ok.2 m

def raw (k : ℕ) [NeZero k] (w : Profile) : Code k where
  stem := if w.1.isEmpty then none else some 0
  mass i := w.1[i.val]?.getD 0
  hole i j := w.2.contains (min i.val j.val,max i.val j.val)

def items (r : RowData) : RowData := if r.isEmpty then [([],[])] else r

def meaning (k : ℕ) [NeZero k] (r : RowData) : Row (K k) :=
  fun a => ∃ x ∈ items r, decode (raw k x) = a

def perm {k : ℕ} [NeZero k] (s : List ℕ) (i : K k) : K k :=
  if s.isEmpty then i else Fin.ofNat k (s[i.val]?.getD 0)
def inv {k : ℕ} [NeZero k] (s : List ℕ) (i : K k) : K k :=
  if s.isEmpty then i else Fin.ofNat k (s.idxOf i.val)

def isPerm (k : ℕ) [NeZero k] (s : List ℕ) :=
  (List.finRange k).all fun i => (inv s (perm s i) == i && perm s (inv s i) == i)

def asEquiv {k : ℕ} [NeZero k] (s : List ℕ) (h : isPerm k s = true) : K k ≃ K k where
  toFun := perm s
  invFun := inv s
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (List.mem_finRange i))).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (List.mem_finRange i))).2

def recolour {k : ℕ} [NeZero k] (s : List ℕ) (u : Code k) : Code k :=
  ⟨u.stem.map (perm s), fun i => u.mass (inv s i),fun i j => u.hole (inv s i) (inv s j)⟩

theorem recolour_ok {k : ℕ} [NeZero k] (s : List ℕ) (h : isPerm k s = true) (u : Code k) :
    decode (recolour s u) = rename (asEquiv s h) (decode u) := rfl

def fits {k : ℕ} [NeZero k] (a b w : Code k) : Bool :=
  let count (i : K k) := a.mass i + b.mass i + (if i = 0 then 1 else 0)
  let d := count 0 - w.mass 0
  (w.stem == some 0) && (a.stem != some 0) && (b.stem != some 0) &&
    (a.stem.isNone || a.stem != b.stem) &&
    (List.finRange k).all (fun i => count i == w.mass i + d) &&
    CheckFacts a b w 0

theorem fits_sound {k : ℕ} [NeZero k] {a b w : Code k} (h : fits a b w = true) :
    Join (decode a) (decode b) (decode w) 0 := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,
    Option.isNone_iff_eq_none,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨top,l⟩,r⟩,diff⟩,mass⟩,ok⟩ := h
  refine ⟨top,l,r,?_,?_,fun _ _ u v => facts ok u v⟩
  · intro i ha hb
    change a.stem = some i at ha
    change b.stem = some i at hb
    rcases diff with e|ne
    · rw [e] at ha; contradiction
    exact ne (ha.trans hb.symm)
  refine ⟨a.mass 0 + b.mass 0 + 1 - w.mass 0, fun i => ?_⟩
  have count := mass i (List.mem_finRange i)
  by_cases e : i = 0 <;> simpa [decode,e] using count

def trial (k : ℕ) [NeZero k] (a b : RowData) (w : Profile) (xy : Choice × Choice) : Bool :=
  match (items a)[xy.1.1]?, (items b)[xy.2.1]? with
  | some u, some v => isPerm k xy.1.2 && isPerm k xy.2.2 &&
      fits (recolour xy.1.2 (raw k u)) (recolour xy.2.2 (raw k v)) (raw k w)
  | _,_ => false

theorem trial_sound {k : ℕ} [NeZero k] {a b : RowData} {w : Profile} {xy : Choice × Choice}
    (h : trial k a b w xy = true) :
    Makes (meaning k a) (meaning k b) (decode (raw k w)) := by
  unfold trial at h
  split at h
  next u v l r =>
    obtain ⟨q,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp q
    refine ⟨_,_,⟨u,List.mem_of_getElem? l,rfl⟩,⟨v,List.mem_of_getElem? r,rfl⟩,
      asEquiv _ f,asEquiv _ g,0,?_⟩
    have e := fits_sound ok
    rwa [recolour_ok _ f,recolour_ok _ g] at e
  contradiction

end Check
end SempleSteel.Cert

/-! ### 8. Checking the finite tables -/

namespace SempleSteel.Cert
namespace Check

def atRow (rs : List RowData) (n : ℕ) := rs[n]?.getD []

def checkRule (k : ℕ) [NeZero k] (rs : List RowData) (ij : Pair) (r : Rule) : Bool :=
  decide (r.1 < rs.length) &&
  sync (trial k (atRow rs ij.1) (atRow rs ij.2)) (items (atRow rs r.1)) r.2

def light (k : ℕ) [NeZero k] (r : RowData) : Bool :=
  (items r).any fun x => (List.finRange k).all fun i => decide ((raw k x).mass i ≤ 1)

def pairs (n : ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (fun j => decide (i ≤ j))).map
    (fun j => (i,j))

def test (k : ℕ) [NeZero k] (rs : List RowData) (rules : List Rule) : Bool :=
  (rs[0]? == some []) &&
  (List.range rs.length).all (fun i => light k (atRow rs i)) &&
  sync (checkRule k rs) (pairs rs.length) rules

theorem meaning_nil {k : ℕ} [NeZero k] : meaning k [] = fun a => a = blank (K k) := by
  funext a
  apply propext
  constructor
  · rintro ⟨x,m,rfl⟩
    simp [items] at m
    subst x
    simp [decode,raw,blank]
  intro e
  subst a
  exact ⟨([],[]),by simp [items],by simp [decode,raw,blank]⟩

theorem makes_flip {k : ℕ} {A B : Row (K k)} {w} (h : Makes A B w) : Makes B A w := by
  obtain ⟨a,b,l,r,s,t,p,g⟩ := h
  exact ⟨b,a,r,l,t,s,p,g.swap⟩

def bookOf {k : ℕ} [NeZero k]
    (rs : List RowData) (rules : List Rule) (ok : test k rs rules = true) : Book (K k) := by
  obtain ⟨h,syncOK⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,bal⟩ := Bool.and_eq_true_iff.mp h
  have z : rs[0]? = some [] := eq_of_beq first
  let A := fun i => meaning k (atRow rs i)
  refine ⟨fun r => ∃ i < rs.length, A i = r,?_,?_,?_⟩
  · refine ⟨0,?_,?_⟩
    · by_contra e
      rw [List.getElem?_eq_none (Nat.le_of_not_gt e)] at z
      contradiction
    unfold A atRow
    rw [z]
    exact meaning_nil
  · rintro _ ⟨i,h,rfl⟩
    obtain ⟨x,mem,load⟩ := List.any_eq_true.mp (List.all_eq_true.mp bal i (List.mem_range.mpr h))
    exact ⟨_,⟨x,mem,rfl⟩,fun j => of_decide_eq_true
      (List.all_eq_true.mp load j (List.mem_finRange j))⟩
  have step (i j : ℕ) (hi : i < rs.length) (hj : j < rs.length) (ij : i ≤ j) :
      ∃ l < rs.length, ∀ w, A l w → Makes (A i) (A j) w := by
    have m : (i,j) ∈ pairs rs.length := List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr hj,decide_eq_true ij⟩,rfl⟩⟩
    obtain ⟨rule,rh⟩ := sync_sound syncOK m
    obtain ⟨bd,certs⟩ := Bool.and_eq_true_iff.mp rh
    refine ⟨rule.1,of_decide_eq_true bd,?_⟩
    rintro w ⟨d,hd,rfl⟩
    obtain ⟨xy,proof⟩ := sync_sound certs hd
    exact trial_sound proof
  rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  rcases le_total i j with ij|ji
  · obtain ⟨l,hl,g⟩ := step i j hi hj ij
    exact ⟨A l,⟨l,hl,rfl⟩,g⟩
  obtain ⟨l,hl,g⟩ := step j i hj hi ji
  exact ⟨A l,⟨l,hl,rfl⟩,fun w hw => makes_flip (g w hw)⟩

end Check
end SempleSteel.Cert

/-! ### 9. Four and five characters -/

namespace SempleSteel.Cert
open EquitableBranches

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem four_checked : Check.test 4 rows4 rules4 = true := by decide +kernel
theorem five_checked : Check.test 5 rows5 rules5 = true := by decide +kernel

def four : Book (Fin 4) := Check.bookOf _ _ four_checked
def five : Book (Fin 5) := Check.bookOf _ _ five_checked

theorem small_attains {X V : Type} [Fintype X] [Fintype V] {T : Core V} {tip : X → V}
    {r k : ℕ} (hr : 2 ≤ r) (bin : T.Binary tip)
    (n : 4 ≤ Fintype.card X) (kr : k = 4 ∨ k = 5)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) : Attains T tip r k := by
  rcases kr with rfl | rfl
  · exact book_attains four (by decide) hr bin n cap
  exact book_attains five (by decide) hr bin n cap

end SempleSteel.Cert

/-! ### 10. Reserving a sibling colour -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section

/-- A branch may be asked to leave all pairs touching either its incoming
colour p or one designated sibling colour t available from below. -/
def bit {C : Type} (H : Finset C) (i : C) : ℕ := if i ∈ H then 1 else 0

def pattern {C : Type} (H : Finset C) (p t : C) : Sig C :=
  ⟨some p, bit H, fun i j => i ≠ p ∧ j ≠ p ∧ i ≠ t ∧ j ≠ t⟩

structure Request {C : Type} (H : Finset C) (p t : C) : Prop where
  ne : p ≠ t
  top : H.card ≠ 0 → p ∈ H
  reserve : t ∈ H → 4 ≤ H.card

def row (C : Type) (n : ℕ) : Row C := fun w =>
  ∃ H : Finset C, ∃ p t, H.card = n ∧ Request H p t ∧ w = pattern H p t

def single (C : Type) : Row C := fun a => a = blank C

def Offers {C : Type} (n : ℕ) (A : Row C) :=
  ∀ H : Finset C, ∀ x y, H.card = n → Request H x y →
  ∃ a, A a ∧ (a = pattern H x y ∨ (a = blank C ∧ H = ∅))

theorem offer_row {C : Type} (n : ℕ) : Offers n (row C n) :=
  fun H x y eq r => ⟨_,⟨H,x,y,eq,r,rfl⟩,Or.inl rfl⟩

theorem offer_leaf {C : Type} : Offers 0 (single C) :=
  fun _ _ _ eq _ => ⟨_,rfl,Or.inr ⟨rfl,card_eq_zero.mp eq⟩⟩

theorem contacts {C : Type} {A : Finset C} {x y : C} {F : Bag C} (view : Sees (pattern A x y) F) :
    ∀ i, i ≠ x → y ≠ x → F y i := by
  change ∃ G, Link x F G ∧ Gives _ x G at view
  obtain ⟨G,l,h,_⟩ := view
  exact fun i n m => (l.same y i m n).mpr (h _ _ (fun q => q.2.2.1 rfl))

theorem force {C : Type} {A B H : Finset C} {p t x y : C} {F : Bag C} (fl : Laws F)
    (l : Sees (pattern A x y) F) (r : Sees (pattern B y x) F)
    (nx : x ≠ p) (ny : y ≠ p) (tx : x ≠ t) (ty : y ≠ t) (ne : x ≠ y) :
    Gives (pattern H p t).hole p F := by
  have edge (i j : C) (miss : ¬ F i j) : (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
    by_cases ix : i = x
    · exact Or.inl ⟨ix,by
        by_contra n
        exact miss (ix.symm ▸ contacts r j n ne)⟩
    by_cases iy : i = y
    · exact Or.inr ⟨iy,by
        by_contra n
        exact miss (iy.symm ▸ contacts l j n ne.symm)⟩
    by_cases jx : j = x
    · exact False.elim (miss (fl.symm (jx.symm ▸ contacts r i iy ne)))
    by_cases jy : j = y
    · exact False.elim (miss (fl.symm (jy.symm ▸ contacts l i ix ne.symm)))
    change ∃ G, Link x F G ∧ Gives _ x G at l
    obtain ⟨G,link,base,_⟩ := l
    exact False.elim (miss (link.bridge i j ix jx (contacts r i iy ne) (contacts r j jy ne)
      (base x i (fun h => h.1 rfl)) (base x j (fun h => h.1 rfl))))
  constructor
  · intro i j avail
    by_contra bad
    rcases edge _ _ bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact avail ⟨nx,ny,tx,ty⟩
    exact avail ⟨ny,nx,ty,tx⟩
  intro sh i j
  by_contra bad
  rcases edge _ _ bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bad (sh _ _ nx ny)
  exact bad (sh _ _ ny nx)

def Layout {C : Type} (m n : ℕ) (H : Finset C) (p t : C) :=
  ∃ A B : Finset C, ∃ x y, A.card = m ∧ B.card = n ∧ Request A x y ∧ Request B y x ∧
    x ≠ p ∧ y ≠ p ∧ x ≠ t ∧ y ≠ t ∧
    ∃ d : ℕ, ∀ i, bit A i + bit B i + (if i = p then 1 else 0) = bit H i + d

theorem mass {C : Type} {A : Finset C} {x y : C}
    (a : Sig C) (h : a = pattern A x y ∨ (a = blank C ∧ A = ∅)) :
    a.load = bit A := by
  rcases h with rfl | ⟨rfl,rfl⟩
  · rfl
  funext i
  simp [bit,blank]

theorem make {C : Type} {H : Finset C} {p t : C}
    {m n : ℕ} {P Q : Row C} (l : Offers m P) (r : Offers n Q)
    (h : Layout m n H p t) : Makes P Q (pattern H p t) := by
  obtain ⟨A,B,x,y,ma,nb,ra,rb,nx,ny,tx,ty,d,hd⟩ := h
  obtain ⟨a,ha,left⟩ := l _ _ _ ma ra
  obtain ⟨b,hb,right⟩ := r _ _ _ nb rb
  have same (z : Sig C) : rename (Equiv.refl C) z = z := by
    unfold rename
    simp
    rfl
  refine ⟨a,b,ha,hb,Equiv.refl _,Equiv.refl _,p,?_⟩
  rw [same,same]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · rcases left with rfl|⟨rfl,_⟩ <;> simp [pattern,blank,nx]
  · rcases right with rfl|⟨rfl,_⟩ <;> simp [pattern,blank,ny]
  · intro i
    rcases left with rfl|⟨rfl,_⟩ <;> rcases right with rfl|⟨rfl,_⟩ <;>
      simp [pattern,blank]
    rintro rfl
    exact ra.ne.symm
  · rw [mass a left,mass b right]
    exact ⟨d,hd⟩
  intro F law sa sb
  rcases left with rfl|⟨rfl,_⟩
  · rcases right with rfl|⟨rfl,_⟩
    · exact force law sa sb nx ny tx ty ra.ne
    change Done F at sb
    exact ⟨fun i j _ => sb _ _,fun _ => sb⟩
  change Done F at sa
  exact ⟨fun i j _ => sa _ _,fun _ => sa⟩

end
end SempleSteel.Cert.Wide

/-! ### 11. Splitting the high colours between branches -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section

theorem apart_two {C : Type} (S : Finset C) (t : C) (size : 2 ≤ S.card) (special : t ∈ S → 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ≠ t ∧ y ≠ t := by
  have two : 1 < (S.erase t).card := by
    by_cases h : t ∈ S
    · rw [card_erase_of_mem h]; have := special h; omega
    rw [erase_eq_of_notMem h]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  exact ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,ne,
    (mem_erase.mp hx).1,(mem_erase.mp hy).1⟩

structure Split {C : Type} (D A B : Finset C) (m n : ℕ) : Prop where
  left : A.card = m
  right : B.card = n
  xor : ∀ i, bit A i + bit B i = bit D i

theorem divide {C : Type} {m n : ℕ} {D : Finset C}
    {x y : C} (size : D.card = m+n) (hm : 0 < m) (hn : 0 < n)
    (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    ∃ A B, Split D A B m n ∧ x ∈ A ∧ y ∈ B ∧ x ∉ B ∧ y ∉ A := by
  obtain ⟨A,l,u,e⟩ := exists_subsuperset_card_eq
    (show ({x} : Finset C) ⊆ D.erase y from singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,hx⟩))
    (show ({x} : Finset C).card ≤ m by rw [card_singleton]; omega)
    (by rw [card_erase_of_mem hy]; omega)
  have sub := u.trans (erase_subset _ _)
  have r : y ∉ A := fun h => (mem_erase.mp (u h)).1 rfl
  have a := singleton_subset_iff.mp l
  refine ⟨A,D \ A,⟨e,?_,?_⟩,a,mem_sdiff.mpr ⟨hy,r⟩,fun h => (mem_sdiff.mp h).2 a,r⟩
  · rw [card_sdiff_of_subset sub,e]; omega
  intro i
  by_cases f : i ∈ A
  · simp [bit,f,sub f]
  simp [bit,f]

def Spread {C : Type} (m n : ℕ) (D : Finset C) (p t : C) :=
  ∃ A B : Finset C, ∃ x y, Split D A B m n ∧ Request A x y ∧ Request B y x ∧
    x ≠ p ∧ y ≠ p ∧ x ≠ t ∧ y ≠ t

theorem Spread.swap {C : Type} {m n : ℕ} {D : Finset C} {p t : C}
    (h : Spread m n D p t) : Spread n m D p t := by
  obtain ⟨A,B,x,y,d,l,r,xp,yp,xt,yt⟩ := h
  exact ⟨B,A,y,x,⟨d.right,d.left,fun i => (Nat.add_comm _ _).trans (d.xor i)⟩,
    r,l,yp,xp,yt,xt⟩

theorem one_side {C : Type} {D : Finset C} {p t : C} [Fintype C] (big : 6 ≤ Fintype.card C) (np : p ∉ D)
    (sp : t ∈ D → 3 ≤ D.card) : Spread D.card 0 D p t := by
  have enough (E : Finset C) (h : E.card ≤ 5) : ∃ y, y ∉ E := by
    have ne : (univ \ E).Nonempty := by
      rw [sdiff_nonempty]
      intro u
      have g := card_le_card u
      rw [card_univ] at g
      omega
    obtain ⟨y,hy⟩ := ne
    exact ⟨y,(mem_sdiff.mp hy).2⟩
  obtain ⟨x,xp,xt,top⟩ : ∃ x, x ≠ p ∧ x ≠ t ∧ (D.card ≠ 0 → x ∈ D) := by
    by_cases h : D.card = 0
    · obtain ⟨x,hx⟩ := enough {p,t} (by
        have l := card_insert_le p ({t} : Finset C); rw [card_singleton] at l; omega)
      simp at hx
      exact ⟨x,hx.1,hx.2,fun e => False.elim (e h)⟩
    have pos : 0 < (D.erase t).card := by
      by_cases e : t ∈ D
      · rw [card_erase_of_mem e]; have := sp e; omega
      rw [erase_eq_of_notMem e]; omega
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨ne,a⟩ := mem_erase.mp hx
    exact ⟨x,fun e => np (e ▸ a),ne,fun _ => a⟩
  let E := if D.card < 4 then insert x D else ({x} : Finset C)
  have le : E.card ≤ 3 := by
    unfold E
    split
    · by_cases e : D.card = 0
      · simp [card_eq_zero.mp e]
      rw [insert_eq_of_mem (top e)];omega
    simp
  have lx := card_insert_le t E
  have ly := card_insert_le p (insert t E)
  obtain ⟨y,h⟩ := enough (insert p (insert t E)) (by omega)
  simp only [mem_insert,not_or] at h
  have ye := h.2.2
  have yx : y ≠ x := by
    rintro rfl
    apply ye
    unfold E; split <;> simp
  refine ⟨D,∅,x,y,⟨rfl,card_empty,by simp [bit]⟩,⟨yx.symm,top,?_⟩,
    ⟨yx,by simp,by simp⟩,xp,h.1,xt,h.2.1⟩
  intro yd
  by_contra small
  apply ye
  unfold E
  rw [if_pos (by omega)]
  exact mem_insert_of_mem yd

theorem spread {C : Type} {m n : ℕ} {D : Finset C} {p t : C} [Fintype C]
    (big : 6 ≤ Fintype.card C) (size : D.card = m+n)
    (np : p ∉ D) (sp : t ∈ D → 3 ≤ D.card) : Spread m n D p t := by
  by_cases l : m = 0
  · subst m; rw [zero_add] at size
    rw [← size]; exact (one_side big np sp).swap
  by_cases r : n = 0
  · subst n; rw [add_zero] at size
    rw [← size]; exact one_side big np sp
  obtain ⟨x,hx,y,hy,ne,xt,yt⟩ := apart_two D t (by omega) sp
  obtain ⟨A,B,d,a,b,u,v⟩ := divide size (by omega) (by omega) hx hy ne
  exact ⟨A,B,x,y,d,⟨ne,fun _ => a,fun e => False.elim (v e)⟩,
    ⟨ne.symm,fun _ => b,fun e => False.elim (u e)⟩,
    fun e => np (e ▸ hx),fun e => np (e ▸ hy),xt,yt⟩

end
end SempleSteel.Cert.Wide

/-! ### 12. Distributing loads in all three cases -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section

/-- When the two high sets must overlap, partition the colours missing
from exactly one child. If there are too few, take both stems in the overlap. -/
theorem gaps {C : Type} [Fintype C] {m n : ℕ} {H : Finset C} {p t : C}
    (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
    {D : Finset C} (d : D = insert p (univ \ H))
    (size : D.card = (Fintype.card C - m) + (Fintype.card C - n)) :
    ∃ A B : Finset C, ∃ x y,
      Split D A B (Fintype.card C - m) (Fintype.card C - n) ∧
      x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ t ∧ y ≠ t ∧
      x ∉ A ∧ y ∉ B ∧ (y ∈ A ∨ 4 ≤ m) ∧ (x ∈ B ∨ 4 ≤ n) := by
  by_cases four : 4 ≤ D.card
  · have pd : p ∈ D := by simp [d]
    have many : 3 ≤ (D.erase p).card := by rw [card_erase_of_mem pd]; omega
    obtain ⟨x,u,y,v,ne,xt,yt⟩ := apart_two (D.erase p) t (by omega) (fun _ => many)
    obtain ⟨xp,xd⟩ := mem_erase.mp u
    obtain ⟨yp,yd⟩ := mem_erase.mp v
    obtain ⟨A,B,s,a,b,r,l⟩ := divide size (by omega) (by omega) yd xd ne.symm
    exact ⟨A,B,x,y,s,ne,xp,yp,xt,yt,l,r,.inl a,.inl b⟩
  have many : 3 ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  obtain ⟨x,u,y,v,ne,xt,yt⟩ := apart_two (univ \ D) t (by omega) (fun _ => many)
  have xd := (mem_sdiff.mp u).2
  have yd := (mem_sdiff.mp v).2
  have pd : p ∈ D := by simp [d]
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨A,B,s,_⟩ := divide size (by omega) (by omega) ha hb ab
  refine ⟨A,B,x,y,s,ne,fun e => xd (e.symm ▸ pd),fun e => yd (e.symm ▸ pd),
    xt,yt,?_,?_,.inr (by omega),.inr (by omega)⟩
  · intro h; have := s.xor x; simp [bit,h,xd] at this
  intro h; have := s.xor y; simp [bit,h,yd] at this

theorem overflow {C : Type} [Fintype C] {m n : ℕ} {H : Finset C} {p t : C}
    (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
    (add : Fintype.card C ≤ m+n) (sz : H.card = m+n+1-Fintype.card C) (hp : p ∈ H) :
    Layout m n H p t := by
  let D := insert p (univ \ H)
  have size : D.card = (Fintype.card C - m) + (Fintype.card C - n) := by
    unfold D
    rw [card_insert_of_notMem (by simp [hp]),card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨A,B,x,y,s,ne,xp,yp,xt,yt,xa,yb,u,v⟩ := gaps (t:=t) big hm hn (H:=H) (p:=p) rfl size
  have ma : (univ \ A).card = m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,s.left]; omega
  have nb : (univ \ B).card = n := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,s.right]; omega
  refine ⟨_,_,x,y,ma,nb,⟨ne,fun _ => by simp [xa],?_⟩,
    ⟨ne.symm,fun _ => by simp [yb],?_⟩,xp,yp,xt,yt,1,?_⟩
  · intro h; rw [ma]; exact u.resolve_left (mem_sdiff.mp h).2
  · intro h; rw [nb]; exact v.resolve_left (mem_sdiff.mp h).2
  intro i
  have comp (E : Finset C) : bit (univ \ E) i + bit E i = 1 := by
    by_cases e : i ∈ E <;> simp [bit,e]
  have link : bit D i + bit H i = 1 + (if i = p then 1 else 0) := by
    by_cases e : i = p
    · subst i; simp [bit,D,hp]
    by_cases u' : i ∈ H <;> simp [bit,D,e,u']
  have a := comp A
  have b := comp B
  have c : bit A i + bit B i = bit D i := s.xor i
  omega

theorem layout {C : Type} [Fintype C] {m n : ℕ} {H : Finset C} {p t : C}
    (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
    (sz : H.card = if m+n+1 < Fintype.card C then m+n+1 else m+n+1-Fintype.card C)
    (req : Request H p t) : Layout m n H p t := by
  split at sz
  · have hp := req.top (by omega)
    have size : (H.erase p).card = m+n := by rw [card_erase_of_mem hp]; omega
    have sp (h : t ∈ H.erase p) : 3 ≤ (H.erase p).card := by
      have := req.reserve (mem_erase.mp h).2; omega
    obtain ⟨A,B,x,y,s,ra,rb,xp,yp,xt,yt⟩ := spread big size (notMem_erase _ _) sp
    refine ⟨A,B,x,y,s.left,s.right,ra,rb,xp,yp,xt,yt,0,?_⟩
    intro i
    rw [s.xor]
    by_cases e : i = p
    · subst i; simp [bit,hp]
    simp [bit,e]
  by_cases h : Fintype.card C ≤ m+n
  · exact overflow big hm hn h sz (req.top (by omega))
  have empty : H = ∅ := card_eq_zero.mp (by omega)
  have size : (univ.erase p).card = m+n := by rw [card_erase_of_mem (mem_univ _),card_univ]; omega
  obtain ⟨A,B,x,y,s,ra,rb,xp,yp,xt,yt⟩ := spread (p:=p) (t:=t) big size (notMem_erase _ _) (by omega)
  refine ⟨A,B,x,y,s.left,s.right,ra,rb,xp,yp,xt,yt,1,?_⟩
  intro i
  rw [s.xor]
  by_cases e : i = p <;> simp [bit,e,empty]

end
end SempleSteel.Cert.Wide

/-! ### 13. Six or more characters -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section

def member {C : Type} [Fintype C] (A : Row C) := A = single C ∨ ∃ n, n < Fintype.card C ∧ A = row C n

theorem offered {C : Type} [Fintype C] (big : 6 ≤ Fintype.card C) {A : Row C} (h : member A) :
    ∃ m, m < Fintype.card C ∧ Offers m A := by
  rcases h with rfl | ⟨m,hm,rfl⟩
  · exact ⟨0,by omega,offer_leaf⟩
  exact ⟨m,hm,offer_row m⟩

def book {C : Type} [Fintype C] (big : 6 ≤ Fintype.card C) : Book C where
  rows := member
  leaf := .inl rfl
  balanced := by
    intro A h
    rcases h with rfl | ⟨n,hn,rfl⟩
    · exact ⟨blank C,rfl,fun _ => Nat.zero_le _⟩
    obtain ⟨H,_,_,sz⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset C))
      (show (∅ : Finset C).card ≤ n by simp) (by rw [card_univ]; omega)
    have g : (univ \ H).Nonempty := by
      rw [sdiff_nonempty]
      intro u; have := card_le_card u; rw [card_univ] at this; omega
    obtain ⟨t,ht⟩ := g
    have out := (mem_sdiff.mp ht).2
    obtain ⟨p,q⟩ : ∃ p, Request H p t := by
      by_cases e : H.card = 0
      · obtain ⟨p,_,_,_,_,pt,_⟩ := apart_two (univ : Finset C) t
          (by rw [card_univ]; omega) (by rw [card_univ]; omega)
        exact ⟨p,⟨pt,fun z => False.elim (z e),fun h => False.elim (out h)⟩⟩
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
      exact ⟨p,⟨fun z => out (z ▸ hp),fun _ => hp,fun h => False.elim (out h)⟩⟩
    refine ⟨_,⟨H,p,t,sz,q,rfl⟩,?_⟩
    intro i; simp [pattern,bit]; split <;> omega
  combine := by
    intro A B a b
    obtain ⟨m,hm,u⟩ := offered big a
    obtain ⟨n,hn,v⟩ := offered big b
    let k := if m+n+1 < Fintype.card C then m+n+1 else m+n+1-Fintype.card C
    have hk : k < Fintype.card C := by unfold k; split <;> omega
    refine ⟨row C k,.inr ⟨k,hk,rfl⟩,?_⟩
    rintro w ⟨H,p,t,sz,q,rfl⟩
    exact make u v (layout big hm hn sz q)

end
end SempleSteel.Cert.Wide

/-! ### 14. The unrestricted upper bound -/

namespace SempleSteel

/-- No upper limit on the number of edges, characters or states. -/
theorem palette_attains {X V : Type} [Fintype X] [Fintype V] {T : Core V} {tip : X → V}
    {k r : ℕ} (four : 4 ≤ k) (hr : 2 ≤ r)
    (bin : T.Binary tip) (n : 4 ≤ Fintype.card X)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) : Attains T tip r k := by
  by_cases small : k ≤ 5
  · exact Cert.small_attains hr bin n (by omega) cap
  exact Cert.book_attains (Cert.Wide.book (by rw [Fintype.card_fin]; omega))
    (by omega) hr bin n cap

/-- Exact minimum on each binary tree at and above the proposed threshold. -/
theorem sharp_upper (n r : ℕ) (hr : 2 ≤ r) (hn : 3*r+1 ≤ n) : ExactAt n r := by
  intro Y W iY iW U u eq bin
  have size : 4 ≤ Fintype.card Y := by omega
  have low := target_iff (k := 3) size hr
  have four : 4 ≤ target (Fintype.card Y) r := by omega
  exact optimal_of_attains U u hr size bin
    (palette_attains four hr bin size ((target_iff size hr).mp le_rfl))

theorem six_state_sharp_upper (n : ℕ) (hn : 19 ≤ n) : ExactAt n 6 :=
  sharp_upper n 6 (by decide) hn

theorem sharp_iff_obstruction : SharpThreshold ↔ ∀ r : ℕ, 4 ≤ r → ¬ ExactAt (3*r) r :=
  ⟨fun h r hr => (h r hr).1, fun h r hr => ⟨h r hr,fun n hn => sharp_upper n r (by omega) hn⟩⟩

end SempleSteel

/-! ## C. The sharp lower obstruction -/

/-! ### 1. The internal snowflake with a chain of arbitrary length -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 3
abbrev Port := I × Bool
abbrev Outside (d : ℕ) := Port ⊕ Fin d
abbrev V (d : ℕ) := Option I ⊕ Outside d

abbrev hub {d : ℕ} : V d := .inl none
abbrev joint {d : ℕ} (j : I) : V d := .inl (some j)
abbrev port {d : ℕ} (p : Port) : V d := .inr (.inl p)
abbrev tail {d : ℕ} (i : Fin d) : V d := .inr (.inr i)

def old : Port → I := Prod.fst
def prev {d : ℕ} (i : Fin d) : Outside d :=
  if i.val = 0 then .inl (0,false) else .inr ⟨i.val-1,by omega⟩

def height {d : ℕ} : V d → ℕ
  | .inl none => 0
  | .inl (some _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr i) => i.val + 3

theorem prev_height {d : ℕ} (i : Fin d) : height (.inr (prev i)) = i.val + 2 := by
  unfold prev
  split <;> simp [height] <;> omega

def tree (d : ℕ) (a : Port → I) : Core (V d) where
  root := hub
  up v := match v with
    | .inl _ => hub
    | .inr (.inl p) => joint (a p)
    | .inr (.inr i) => .inr (prev i)
  depth := height
  fixed := rfl
  decreases := by
    rintro (_|(_|_)) h
    · rename_i o; cases o
      · exact False.elim (h rfl)
      exact Nat.zero_lt_succ _
    · exact Nat.lt_succ_self _
    rename_i i
    change height (.inr (prev i)) < i.val + 3
    rw [prev_height]; omega

def Paired (a : Port → I) := ∀ j, ∃ p q : Port, p ≠ q ∧
    ∀ r : Port, a r = j ↔ r = p ∨ r = q

theorem old_paired : Paired old := by
  intro j
  refine ⟨(j,false),(j,true),by simp,?_⟩
  rintro ⟨i,b⟩; cases b <;> simp [old]

theorem hub_iff {d : ℕ} {a : Port → I} (v : V d) :
    (tree d a).Adj hub v ↔ ∃ j, v = joint j := by
  rcases v with (_|(_|_))
  · rename_i o; cases o <;> simp [Core.Adj,tree,hub,joint]
  · simp [Core.Adj,tree,hub,joint]
  simp [Core.Adj,tree,hub,joint]

theorem joint_iff {d : ℕ} {a : Port → I} (j : I) (v : V d) :
    (tree d a).Adj (joint j) v ↔ v = hub ∨ ∃ p, v = port p ∧ a p = j := by
  rcases v with (_|(_|_))
  · rename_i o; cases o <;> simp [Core.Adj,tree,hub,joint,port]
  · simp [Core.Adj,tree,hub,joint,port]
  simp [Core.Adj,tree,hub,joint,port]

def deg {d : ℕ} (T : Core (V d)) (v : V d) := (univ.filter (T.Adj v)).card

theorem hub_deg {d : ℕ} {a : Port → I} : deg (tree d a) hub = 3 := by
  unfold deg
  have eq : univ.filter ((tree d a).Adj hub) = univ.image joint := by
    ext v; simp [hub_iff,eq_comm]
  rw [eq,card_image_of_injective _ (by intro i j eq; simpa [joint] using eq),card_univ]
  exact Fintype.card_fin _

theorem joint_deg {d : ℕ} {a : Port → I} (pair : Paired a) (j : I) : deg (tree d a) (joint j) = 3 := by
  obtain ⟨p,q,ne,e⟩ := pair j
  have eq : univ.filter ((tree d a).Adj (joint j)) = {hub,port p,port q} := by
    ext v; simp [joint_iff,e,and_or_left,exists_or]
  unfold deg
  rw [eq]; simp [hub,port,ne]

end
end SempleSteel.Snow

/-! ### 2. Completing the binary tree with labelled leaves -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

def children {d : ℕ} (u : Outside d) := (univ : Finset (V d)).filter
  (fun v => ∃ i : Fin d, v = tail i ∧ prev i = u)

theorem child_depth {d : ℕ} {u : Outside d} {v : V d} (h : v ∈ children u) :
    height v = height (.inr u) + 1 := by
  obtain ⟨i,rfl,rfl⟩ := (mem_filter.mp h).2
  rw [prev_height]; rfl

theorem outside_degree {d : ℕ} {a : Port → I} (u : Outside d) :
    deg (tree d a) (.inr u) = (children u).card + 1 := by
  have eq : univ.filter ((tree d a).Adj (.inr u)) =
      insert ((tree d a).up (.inr u)) (children u) := by
    ext v
    rw [mem_filter,mem_insert]
    simp only [Core.Adj,children,mem_filter,mem_univ,true_and]
    rcases v with (o|(_|_)) <;> simp [tree,hub,joint,tail,eq_comm]
  unfold deg
  rw [eq,card_insert_of_notMem]
  intro h
  have l := child_depth h
  have b := (tree d a).decreases (.inr u) (by simp [tree,hub])
  change height ((tree d a).up (.inr u)) < height (.inr u) at b
  omega

theorem outside_small {d : ℕ} {a : Port → I} (u : Outside d) : deg (tree d a) (.inr u) ≤ 2 := by
  rw [outside_degree]
  suffices (children u).card ≤ 1 by omega
  apply card_le_one.mpr
  intro v hv w hw
  have e := (child_depth hv).trans (child_depth hw).symm
  obtain ⟨i,rfl,_⟩ := (mem_filter.mp hv).2
  obtain ⟨j,rfl,_⟩ := (mem_filter.mp hw).2
  simp [height] at e
  rw [Fin.ext e]

abbrev Label (d : ℕ) := Σ v : V d, Fin (3 - deg (tree d old) v)
abbrev tip {d : ℕ} (l : Label d) : V d := l.1

theorem count {d : ℕ} (v : V d) : (univ.filter (fun l : Label d => tip l = v)).card =
    3 - deg (tree d old) v := by
  let f := fun i : Fin (3 - deg (tree d old) v) => (⟨v,i⟩ : Label d)
  have eq : univ.filter (fun l : Label d => tip l = v) = univ.image f := by
    ext l
    rw [mem_filter,mem_image]
    rcases l with ⟨w,i⟩
    constructor
    · rintro ⟨_,e⟩; change w = v at e; subst w; exact ⟨i,mem_univ _,rfl⟩
    rintro ⟨j,_,e⟩; exact ⟨mem_univ _,congrArg tip e.symm⟩
  rw [eq,card_image_of_injective _ (by intro i j eq; simpa [f] using eq),card_univ,Fintype.card_fin]

theorem binary {d : ℕ} {a : Port → I} (pair : Paired a) : (tree d a).Binary tip := by
  intro v
  unfold Core.degree
  suffices h : (univ.filter (fun l : Label d => tip l = v)).card + deg (tree d a) v = 3 by
    refine Eq.trans (congrArg (fun s : Finset (Label d) => s.card + deg (tree d a) v) ?_) h
    ext l; simp
  rw [count]
  rcases v with (o|u)
  · cases o with
    | none => rw [hub_deg,hub_deg]
    | some j => rw [joint_deg old_paired,joint_deg pair]
  have small := outside_small (a:=old) u
  rw [outside_degree] at small
  rw [outside_degree,outside_degree]
  omega

theorem label_size (d : ℕ) : Fintype.card (Label d) = 12 + d := by
  rw [← (tree d old).binary_size (binary old_paired)]
  simp [V,Outside,Port,I,Fintype.card_prod]; omega

theorem tip_out {d : ℕ} (l : Label d) : ∃ u, tip l = Sum.inr u := by
  rcases l with ⟨o|u,h⟩
  · have b : 0 < 3 - deg (tree d old) (.inl o) := Nat.zero_lt_of_lt h.isLt
    cases o with
    | none => rw [hub_deg] at b; omega
    | some j => rw [joint_deg old_paired] at b; omega
  exact ⟨u,rfl⟩

theorem port_label {d : ℕ} (p : Port) : ∃ l : Label d, tip l = port p := by
  have small := outside_small (a:=old) (Sum.inl p : Outside d)
  exact ⟨⟨port p,⟨0,by unfold port; omega⟩⟩,rfl⟩

end
end SempleSteel.Snow

/-! ### 3. Two incident edges cannot have the same mark -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

/-- Deleting a point with at most one neighbour in a connected
region leaves the rest connected. -/
theorem prune {W : Type} {T : Core W} {P : W → Prop} {x w : W} (cv : T.Convex P)
    (only : ∀ z, T.Adj x z → P z → z = w) :
    T.Joined (fun z => P z ∧ z ≠ x) := by
  intro a b ha hb
  have aux {z} (h : T.Within P a z) :
      T.Within (fun u => P u ∧ u ≠ x) a (if z = x then w else z) ∧ P z := by
    induction h with
    | stay pa => rw [if_neg ha.2]; exact ⟨.stay ha,pa⟩
    | @next u v _ adj pv ih =>
      refine ⟨?_,pv⟩
      by_cases e : u = x
      · subst u
        have ne := (T.ne_of_adj adj).symm
        rw [if_neg ne,only v adj pv]
        simpa only [if_true] using ih.1
      have path := ih.1
      rw [if_neg e] at path
      by_cases f : v = x
      · subst v
        rw [if_pos rfl,← only u (T.flip adj) ih.2]; exact path
      rw [if_neg f]; exact .next path adj ⟨pv,f⟩
  have h := (aux (T.convex_joined cv ha.1 hb.1)).1
  rw [if_neg hb.2] at h
  exact h

def Mark {W X S C : Type} (T : Core W) (t : X → W) (χ : X → C → S) (i : C) (x y : W) :=
  ∃ s u, Hull T t χ i s x ∧ Hull T t χ i u y ∧ s ≠ u

theorem Mark.symm {W X S C : Type} {T : Core W} {t : X → W} {χ : X → C → S} {i : C} {x y : W}
    (m : Mark T t χ i x y) : Mark T t χ i y x := by
  obtain ⟨s,u,p,q,e⟩ := m
  exact ⟨u,s,q,p,e.symm⟩

theorem Mark.blocks {W X S C : Type} {T : Core W} {t : X → W} {χ : X → C → S} {i : C} {x y : W}
    (m : Mark T t χ i x y) (ok : DisjointHulls T t χ) {s : S}
    (p : Hull T t χ i s x) (q : Hull T t χ i s y) : False := by
  obtain ⟨a,b,l,r,e⟩ := m
  exact e ((ok _ _ _ _ l p).trans (ok _ _ _ _ q r))

theorem exclusive {W X S C : Type} {T : Core W} {t : X → W} {χ : X → C → S} {i : C} {x y z w : W}
    (ok : DisjointHulls T t χ)
    (free : ∀ l, t l ≠ x) (three : ∀ v, T.Adj x v → v = y ∨ v = z ∨ v = w)
    (left : Mark T t χ i x y) (right : Mark T t χ i x z) : False := by
  obtain ⟨s,h⟩ : ∃ s, Hull T t χ i s x := by
    obtain ⟨s,_,e,_⟩ := left; exact ⟨s,e⟩
  have only (v : W) (adj : T.Adj x v) (p : Hull T t χ i s v) : v = w := by
    rcases three v adj with rfl|rfl|e
    · exact False.elim (left.blocks ok h p)
    · exact False.elim (right.blocks ok h p)
    exact e
  have n := h _ (prune (hull_convex T t χ i s) only)
    (fun l e rep => ⟨fun _ _ inc => inc l e rep, free l⟩)
  exact n.2 rfl

theorem marked {W X S C : Type} {T : Core W} {t : X → W} {χ : X → C → S} {x : W}
    [Fintype X] [Fintype W] (bin : T.Binary t) (defn : Defines T t χ)
    (ne : x ≠ T.root) : ∃ i, Mark T t χ i x (T.up x) := by
  let R : Regions T C S := ⟨Hull T t χ,hull_convex T t χ,(display_iff T t χ).mp defn.1⟩
  obtain ⟨i,a,b,u,v,h⟩ := necessary χ R bin defn
    (fun l _ rep _ _ inc => inc l rfl rep) x ne
  exact ⟨i,_,_,u,v,h⟩

end
end SempleSteel.Snow

/-! ### 4. Three characters force a local edge colouring -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

theorem trio : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c → ∀ x : I, x = a ∨ x = b ∨ x = c := by
  decide

theorem third : ∀ a b : I, ∃ c : I, a ≠ c ∧ b ≠ c := by decide

theorem central {d : ℕ} {S : Type} {χ : Label d → I → S}
    {i j k : I} (ok : DisjointHulls (tree d old) tip χ)
    (m : Mark (tree d old) tip χ i (joint j) hub)
    (n : Mark (tree d old) tip χ i (joint k) hub) : j = k := by
  by_contra ne
  obtain ⟨c,u,v⟩ := third j k
  apply exclusive (w := joint c) ok _ _ m.symm n.symm
  · intro l; obtain ⟨x,e⟩ := tip_out l; simp [e,hub]
  intro z adj
  obtain ⟨x,rfl⟩ := (hub_iff _).mp adj
  rcases trio j k c ne u v x with rfl|rfl|rfl <;> simp

theorem around {d : ℕ} (j : I) (b : Bool) (v : V d) (adj : (tree d old).Adj (joint j) v) :
    v = hub ∨ v = port (j,b) ∨ v = port (j,!b) := by
  rcases (joint_iff _ _).mp adj with e | ⟨⟨i,c⟩,rfl,h⟩
  · exact .inl e
  change i = j at h
  subst i; cases c <;> cases b <;> simp

structure Paint {d : ℕ} {S : Type} (χ : Label d → I → S) where
  f : I ≃ I
  g : Port → I
  stem : ∀ j, Mark (tree d old) tip χ (f j) (joint j) hub
  edge : ∀ p, Mark (tree d old) tip χ (g p) (port p) (joint p.1)
  diff : ∀ p, g p ≠ f p.1
  fork : ∀ j, g (j,false) ≠ g (j,true)

theorem paint {d : ℕ} {S : Type} {χ : Label d → I → S}
    (defn : Defines (tree d old) tip χ) : Nonempty (Paint χ) := by
  have ok := (display_iff _ _ _).mp defn.1
  have stems (j : I) : ∃ i, Mark (tree d old) tip χ i (joint j) hub :=
    marked (binary old_paired) defn (x:=joint j) (by simp [tree,joint,hub])
  have edges (p : Port) : ∃ i, Mark (tree d old) tip χ i (port p) (joint p.1) :=
    marked (binary old_paired) defn (x:=port p) (by simp [tree,port,hub])
  choose f hf using stems
  choose g hg using edges
  have inj : Function.Injective f := by
    intro j k e; exact central ok (hf j) (e.symm ▸ hf k)
  let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have no (j : I) (l : Label d) : tip l ≠ joint j := by
    obtain ⟨x,e⟩ := tip_out l; simp [e,joint]
  refine ⟨F,g,hf,hg,?_,?_⟩
  · rintro ⟨j,b⟩ e
    change g (j,b) = f j at e
    exact exclusive ok (no j) (around j b) (hf j) (e ▸ (hg (j,b)).symm)
  intro j e
  have sides (v : V d) (adj : (tree d old).Adj (joint j) v) :
      v = port (j,false) ∨ v = port (j,true) ∨ v = hub := by
    rcases around j false v adj with h|h|h
    · exact .inr (.inr h)
    · exact .inl h
    exact .inr (.inl h)
  exact exclusive ok (no j) sides (hg (j,false)).symm (e.symm ▸ (hg (j,true)).symm)

theorem Paint.shared {d : ℕ} {S : Type} {χ : Label d → I → S}
    (P : Paint χ) (ok : DisjointHulls (tree d old) tip χ)
    {s : S} {i j : I} (ne : i ≠ P.f j) (h : Hull (tree d old) tip χ i s (joint j)) :
    Hull (tree d old) tip χ i s hub := by
  let k := P.f.symm i
  have m : Mark (tree d old) tip χ i (joint k) hub := by
    simpa [k] using P.stem (P.f.symm i)
  obtain ⟨u,v,_,b,_⟩ := m
  by_cases e : s = v
  · exact e.symm ▸ b
  have eq := central ok (show Mark (tree d old) tip χ i (joint j) hub from ⟨s,v,h,b,e⟩)
    (by simpa [k] using P.stem (P.f.symm i) : Mark (tree d old) tip χ i (joint k) hub)
  exact False.elim (ne (by rw [eq]; simp [k]))

end
end SempleSteel.Snow

/-! ### 5. A different matching of the six outer branches -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

def Cross (a : Port → I) := (∀ p, p.1 ≠ a p) ∧ ∀ i, a (i,false) ≠ a (i,true)

theorem twist {d : ℕ} {S : Type} {χ : Label d → I → S} (P : Paint χ) :
    ∃ a, Cross a ∧ ∀ p, P.g p ≠ P.f (a p) := by
  choose a ha using fun p : Port => third p.1 (P.f.symm (P.g p))
  have avoid (p : Port) : P.g p ≠ P.f (a p) := by
    intro e; exact (ha p).2 (by rw [e]; simp)
  refine ⟨a,⟨fun p => (ha p).1,?_⟩,avoid⟩
  intro j eq
  have n : P.f j ≠ P.f (a (j,false)) := P.f.injective.ne (ha (j,false)).1
  have m := P.diff (j,false)
  have u := P.diff (j,true)
  have b := avoid (j,true)
  rw [← eq] at b
  exact (trio _ _ _ n m.symm (avoid (j,false)).symm (P.g (j,true))).elim u
    (fun h => h.elim b (P.fork j).symm)

theorem Cross.paired {a : Port → I} (h : Cross a) : Paired a := by
  intro j
  have hit (i : I) (ne : j ≠ i) : ∃ b, ∀ c, a (i,c) = j ↔ c = b := by
    rcases trio _ _ _ (h.1 (i,false)) (h.1 (i,true)) (h.2 i) j with e|e|e
    · exact False.elim (ne e)
    · refine ⟨false,?_⟩
      have n := (h.2 i).symm
      intro c; cases c <;> simp [e,n]
    refine ⟨true,?_⟩
    have n := h.2 i
    intro c; cases c <;> simp [e,n]
  obtain ⟨x,y,jx,jy,xy⟩ := (show ∀ k : I, ∃ x y, k ≠ x ∧ k ≠ y ∧ x ≠ y by decide) j
  obtain ⟨b,hb⟩ := hit x jx
  obtain ⟨c,hc⟩ := hit y jy
  refine ⟨(x,b),(y,c),by simp [xy],?_⟩
  rintro ⟨i,t⟩
  rcases trio j x y jx jy xy i with rfl|rfl|rfl
  · simp [(h.1 (_,t)).symm,jx,jy]
  · simp [hb,xy]
  simp [hc,xy.symm]

theorem port_neighbour {d : ℕ} {a : Port → I} {w : V d} {p : Port} (adj : (tree d a).Adj w (port p)) :
    w = joint (a p) ∨ ∃ i, w = tail i ∧ prev i = Sum.inl p := by
  rcases adj with ⟨_,h⟩|⟨_,h⟩
  · right
    rcases w with (o|(_|i)) <;> simp [tree,port,hub,joint] at h
    exact ⟨i,rfl,h⟩
  exact .inl h.symm

theorem changed {d : ℕ} {a : Port → I} (h : Cross a) : ¬ SameTree (tree d old) (tree d a) tip tip := by
  rintro ⟨f,adj,leaves⟩
  have fixed (p : Port) : f (port p) = port p := by
    obtain ⟨l,e⟩ := port_label (d:=d) p
    rw [← e]; exact leaves l
  have near (b : Bool) := (adj (joint 0) (port (0,b))).mp
    ((joint_iff _ _).mpr (.inr ⟨_,rfl,rfl⟩))
  have pair (b : Bool) := port_neighbour (by simpa only [fixed] using near b :
      (tree d a).Adj (f (joint 0)) (port (0,b)))
  rcases pair false with e|⟨i,e,r⟩ <;> rcases pair true with g|⟨j,g,s⟩ <;>
    rw [e] at g <;> simp [joint,tail,h.2] at g
  subst j; rw [r] at s; simp at s

end
end SempleSteel.Snow

/-! ### 6. Transferring each state to the second tree -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

/-- Pull back a single character. For the colour of stem k, the old
hub state now occupies joint k. The old joint k state takes the
new hub and both other joints. Nothing changes outside the centre. -/
def back {d : ℕ} (k : I) : V d → V d
  | .inl none => joint k
  | .inl (some j) => if j = k then hub else joint k
  | .inr u => .inr u

theorem from_out {d : ℕ} (k : I) {u : Outside d} {y : V d} (ne : Sum.inr u ≠ y)
    (le : height y ≤ height (.inr u)) :
    Sum.inr u ≠ back k y ∧ height (back k y) ≤ height (.inr u) := by
  rcases y with (o|v)
  · cases o <;> cases u <;> simp [back,joint,hub,height] <;> split <;>
      simp
  exact ⟨ne,le⟩

theorem restore {d : ℕ} {S : Type} {χ : Label d → I → S} {a : Port → I}
    (P : Paint χ) (ok : DisjointHulls (tree d old) tip χ)
    (h : Cross a) (avoid : ∀ p, P.g p ≠ P.f (a p)) (k : I) (s : S) :
    (tree d a).Convex (fun v => Hull (tree d old) tip χ (P.f k) s (back k v)) := by
  intro x y hx hy ne le
  change height y ≤ height x at le
  rcases x with (o|u)
  · cases o with
    | none => exact hx
    | some j =>
      change Hull _ _ _ _ _ (joint k)
      by_cases eq : j = k
      · subst j
        rcases y with (v|(_|_))
        · cases v with
          | none => exact hy
          | some i =>
            have n : i ≠ k := fun e => ne (by rw [e])
            simpa only [back,if_neg n] using hy
        · simp [height] at le
        simp [height] at le
      simpa only [back,if_neg eq] using hx
  obtain ⟨other,depth⟩ := from_out k ne le
  have above := hull_convex (tree d old) tip χ (P.f k) s
    (x:=.inr u) (y:=back k y) hx hy other depth
  rcases u with (p|i)
  · change Hull _ _ _ _ _ (joint p.1) at above
    change Hull _ _ _ _ _ (if a p = k then hub else joint k)
    rcases trio _ _ _ (P.diff p) (avoid p) (P.f.injective.ne (h.1 p)) (P.f k) with e|e|e
    · have m : Mark (tree d old) tip χ (P.f k) (port p) (joint p.1) :=
        e.symm ▸ P.edge p
      exact False.elim (m.blocks ok hx above)
    · have eq := P.f.injective e
      subst k; rw [if_neg (h.1 p).symm]; exact above
    have eq := P.f.injective e
    rw [if_pos eq.symm]
    exact P.shared ok (P.f.injective.ne (by rw [eq]; exact (h.1 p).symm)) above
  exact above

theorem impossible {d : ℕ} {S : Type} (χ : Label d → I → S) : ¬ Defines (tree d old) tip χ := by
  intro defn
  obtain ⟨P⟩ := paint defn
  have ok := (display_iff _ _ _).mp defn.1
  obtain ⟨a,h,avoid⟩ := twist P
  let R : Regions (tree d a) I S :=
    { has := fun i s v => Hull (tree d old) tip χ i s (back (P.f.symm i) v)
      convex := by
        intro i s
        simpa using restore P ok h avoid (P.f.symm i) s
      unique := fun _ _ _ _ => ok _ _ _ _ }
  have display : Displays (tree d a) tip χ := by
    refine ⟨R,?_⟩
    intro l i rep
    change Hull _ _ _ _ _ (back (P.f.symm i) (tip l))
    have id : back (P.f.symm i) (tip l) = tip l := by
      obtain ⟨u,e⟩ := tip_out l; rw [e]; rfl
    rw [id]; exact fun _ _ inc => inc l rfl rep
  exact changed h (defn.2 _ _ _ (fun v => (binary h.paired v).ge) display)

theorem obstruction (r : ℕ) (hr : 4 ≤ r) : ¬ ExactAt (3*r) r := by
  let d := 3*r - 12
  have n : Fintype.card (Label d) = 3*r := by rw [label_size]; unfold d; omega
  have size : 4 ≤ Fintype.card (Label d) := by omega
  have b := target_iff (k:=2) size (by omega : 2 ≤ r)
  have c := target_iff (k:=3) size (by omega : 2 ≤ r)
  have e : target (Fintype.card (Label d)) r = 3 := by omega
  intro exactAt
  have att := (exactAt _ _ (tree d old) tip n (binary old_paired)).1
  rw [e] at att
  obtain ⟨S,χ,_,defn⟩ := att
  exact impossible χ defn

end
end SempleSteel.Snow

namespace SempleSteel

/-- For r ≥ 4 the optimum is attained on every tree from 3r+1
leaves onwards, and fails on some tree at 3r leaves. -/
theorem sharp_threshold : SharpThreshold :=
  sharp_iff_obstruction.mpr Snow.obstruction

/-- The first size from which the counting bound always suffices. -/
theorem threshold_iff (r N : ℕ) (hr : 4 ≤ r) :
    (∀ n, N ≤ n → ExactAt n r) ↔ 3*r+1 ≤ N := by
  constructor
  · intro h
    by_contra bad
    exact Snow.obstruction r hr (h (3*r) (by omega))
  intro h n hn
  exact sharp_upper n r (by omega) (by omega)

end SempleSteel

/-! ## D. Executable construction -/

/-! ### 1. The certificate survives a change of root -/

namespace SempleSteel.Build
open Finset Cert

theorem owner_flip {V : Type} {T : Core V} {x y : V} (h : T.Adj x y) : T.owner x y = T.owner y x := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [T.owner_child n,T.owner_down (show T.Child (T.up x) x from ⟨n,rfl⟩)]
  rw [T.owner_child n,T.owner_down (show T.Child (T.up y) y from ⟨n,rfl⟩)]

theorem reverseLink {k : ℕ} {i : Fin k} {A B : Bag (Fin k)} (h : Link i A B) : Link i B A := by
  refine ⟨fun x y a b => (h.same _ _ a b).symm,?_⟩
  intro x y a b p q r s
  exact (h.same _ _ a b).mp (h.bridge _ _ a b r s p q)

theorem along {V X : Type} {k : ℕ} {T : Core V} {tip : X → V} {c : V → Fin k}
    {F} (m : Model T tip c F) {x y} (adj : T.Adj x y) :
    Link (c (T.owner x y)) (F x) (F y) := by
  rcases adj with ⟨n,rfl⟩|h
  · rw [T.owner_child n]; exact reverseLink (m.edge ⟨n,rfl⟩)
  rw [T.owner_down h]; exact m.edge h

def transport {V : Type} {k : ℕ} (U T : Core V) (c : V → Fin k) (x : V) := c (U.owner x (T.up x))

theorem same_colour {V : Type} {k : ℕ} {T U : Core V}
    (adj : ∀ x y, U.Adj x y ↔ T.Adj x y) (c : V → Fin k)
    {x y : V} (e : T.Adj x y) :
    transport U T c (T.owner x y) = c (U.owner x y) := by
  unfold transport
  rcases (T.owner_spec e).2 with ⟨a,b⟩|⟨a,b⟩
  · rw [b,a]
  rw [b,a,owner_flip ((adj _ _).mpr e)]

theorem carry {V X : Type} {k : ℕ} {T U : Core V} {tip : X → V} {c : V → Fin k}
    (adj : ∀ x y, U.Adj x y ↔ T.Adj x y) {F}
    (m : Model T tip (transport U T c) F) : Model U tip c F := by
  refine ⟨m.laws,m.leaf,?_⟩
  intro x y e
  have a := (adj _ _).mp (U.child_adj e)
  have h := along m a
  rw [same_colour adj _ a,U.owner_down e] at h
  exact h

theorem edge_iff {V : Type} {T : Core V} {C : Type} [Fintype V] {d : V → C} {i : C} {x : V} :
    x ∈ T.edgesOf d i ↔ x ≠ T.root ∧ d x = i := by
  classical
  simp [Core.edgesOf]

theorem bounded {V : Type} {k : ℕ} {T U : Core V} [Fintype V] (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
    (c : V → Fin k) (i : Fin k) : T.load (transport U T c) i ≤ U.load c i := by
  classical
  apply card_le_card_of_injOn (fun x => U.owner x (T.up x))
  · intro x hx
    obtain ⟨h,e⟩ := edge_iff.mp hx
    have q := (adj _ _).mpr (.inl ⟨h,rfl⟩ : T.Adj x (T.up x))
    exact edge_iff.mpr ⟨(U.owner_spec q).1,e⟩
  intro x hx y hy e
  have a := (edge_iff.mp hx).1
  have b := (edge_iff.mp hy).1
  rcases U.owner_endpoints ((adj x (T.up x)).mpr (.inl ⟨a,rfl⟩))
    ((adj y (T.up y)).mpr (.inl ⟨b,rfl⟩)) e with r|⟨p,q⟩
  · exact r.1
  have l := T.decreases x a
  have m := T.decreases y b
  rw [q] at l; rw [← p] at m; omega

theorem book_exists {k : ℕ} (four : 4 ≤ k) : Nonempty (Book (Fin k)) := by
  by_cases h : 6 ≤ k
  · exact ⟨Wide.book (by rw [Fintype.card_fin]; omega)⟩
  rcases (by omega : k = 4 ∨ k = 5) with rfl|rfl
  · exact ⟨Cert.four⟩
  exact ⟨Cert.five⟩

theorem available {V X : Type} {k : ℕ} {T : Core V} {tip : X → V} [Fintype V] [Fintype X] {r : ℕ}
    (bin : T.Binary tip) (n : 4 ≤ Fintype.card X) (four : 4 ≤ k) (hr : 2 ≤ r)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) :
    ∃ c : V → Fin k, T.Proper c ∧ (∀ i, T.load c i + 1 ≤ r) ∧
      ∀ F, Model T tip c F → ∀ v, Done (F v) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨b⟩ := book_exists four
  obtain ⟨U,adj,ub,z,hz⟩ := Core.orient bin n
  obtain ⟨c,pr,bal,m⟩ := rooted_model b ub hz
  refine ⟨transport U T c,?_,?_,fun _ h => m _ (carry adj h)⟩
  · intro x y z e f g
    rw [same_colour adj _ e,same_colour adj _ f] at g
    exact pr ((adj _ _).mpr e) ((adj _ _).mpr f) g
  intro i
  have size := U.binary_size ub
  exact le_trans (Nat.add_le_add_right (bounded adj c i) 1)
    (U.load_bound c (by omega) bal (by rw [Fintype.card_fin]; omega) i)

end SempleSteel.Build

/-! ### 2. Propagating pair intersections to a fixed point -/

namespace SempleSteel.Build
open Finset Cert

abbrev Facts (V : Type) (k : ℕ) := Finset (V × Fin k × Fin k)

def infer {V X : Type} {k : ℕ} (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) (x : V) (i j : Fin k) : Prop :=
  (x,i,j) ∈ B ∨ i = j ∨ (x,j,i) ∈ B ∨ (∃ l, tip l = x) ∨
  ∃ y, T.Adj x y ∧
    let a := c (T.owner x y)
    i ≠ a ∧ j ≠ a ∧ ((y,i,j) ∈ B ∨
      ((x,a,i) ∈ B ∧ (x,a,j) ∈ B ∧ (y,a,i) ∈ B ∧ (y,a,j) ∈ B))

instance {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) (x : V) (i j : Fin k) : Decidable (infer T tip c B x i j) := by
  unfold infer Core.Adj
  exact inferInstance

def step {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) : Facts V k :=
  univ.filter fun z => infer T tip c B z.1 z.2.1 z.2.2

theorem step_iff {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    {B : Facts V k} {x : V} {i j : Fin k} :
    (x,i,j) ∈ step T tip c B ↔ infer T tip c B x i j := by simp [step]

theorem grows {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) : B ⊆ step T tip c B := by
  rintro ⟨x,i,j⟩ h; exact (step_iff _ _ _).mpr (.inl h)

def close {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) : Facts V k :=
  if _h : step T tip c B = B then B else close T tip c (step T tip c B)
termination_by Fintype.card (V × Fin k × Fin k) - B.card
decreasing_by
  have s : B ⊂ step T tip c B := (grows T tip c B).ssubset_of_ne (Ne.symm _h)
  have l := card_lt_card s
  have u := card_le_univ (step T tip c B)
  omega

theorem fixed {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) :
    step T tip c (close T tip c B) = close T tip c B := by
  induction B using close.induct T tip c with
  | case1 B h => rw [close,dif_pos h]; exact h
  | case2 B h ih => rw [close,dif_neg h]; exact ih

theorem is_model {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (B : Facts V k) (h : step T tip c B = B) :
    Model T tip c (fun x i j => (x,i,j) ∈ B) := by
  have add {x i j} (p : infer T tip c B x i j) : (x,i,j) ∈ B :=
    h ▸ (step_iff T tip c).mpr p
  have send {x y i j} (e : T.Adj x y) (a : i ≠ c (T.owner x y)) (b : j ≠ c (T.owner x y))
      (r : (y,i,j) ∈ B ∨
        ((x,c (T.owner x y),i) ∈ B ∧ (x,c (T.owner x y),j) ∈ B ∧
        (y,c (T.owner x y),i) ∈ B ∧ (y,c (T.owner x y),j) ∈ B)) : (x,i,j) ∈ B :=
    add (.inr (.inr (.inr (.inr ⟨y,e,a,b,r⟩))))
  refine ⟨fun _ => ⟨fun _ => add (.inr (.inl rfl)),fun a => add (.inr (.inr (.inl a)))⟩,
    fun l _ _ => add (.inr (.inr (.inr (.inl ⟨l,rfl⟩)))),?_⟩
  intro x y e
  have f := @send x y
  have g := @send y x
  rw [T.owner_down e] at f
  rw [owner_flip (T.flip (T.child_adj e)),T.owner_down e] at g
  exact ⟨fun i j a b => ⟨fun p => @g i j (T.flip (T.child_adj e)) a b (.inl p),
    fun p => @f i j (T.child_adj e) a b (.inl p)⟩,
    fun i j a b p q r s => @f i j (T.child_adj e) a b (.inr ⟨p,q,r,s⟩)⟩

theorem sound {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    {F} (m : Model T tip c F) (B : Facts V k)
    (sub : ∀ x i j, (x,i,j) ∈ B → F x i j) :
    ∀ x i j, (x,i,j) ∈ close T tip c B → F x i j := by
  induction B using close.induct T tip c with
  | case1 B h => rw [close,dif_pos h]; exact sub
  | case2 B h ih =>
    rw [close,dif_neg h]
    apply ih
    intro x i j q
    rcases (step_iff _ _ _).mp q with u|rfl|u|⟨l,rfl⟩|⟨y,e,a,b,r⟩
    · exact sub _ _ _ u
    · exact (m.laws _).refl _
    · exact (m.laws _).symm (sub _ _ _ u)
    · exact m.leaf _ _ _
    rcases r with l|⟨u,v,w,z⟩
    · exact ((along m e).same i j a b).mpr (sub _ _ _ l)
    exact (along m e).bridge i j a b (sub _ _ _ u) (sub _ _ _ v) (sub _ _ _ w) (sub _ _ _ z)

end SempleSteel.Build

/-! ### 3. Checking a colouring and reading out the states -/

namespace SempleSteel.Build
open Finset Cert

def check {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (r : ℕ) : Bool :=
  @decide (T.Proper c) (by unfold Core.Proper Core.Adj; infer_instance) &&
    decide (∀ i, (univ.filter (fun v => v ≠ T.root ∧ c v = i)).card + 1 ≤ r) &&
    decide (close T tip c ∅ = univ)

theorem check_iff {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    (r : ℕ) : check T tip c r = true ↔
    T.Proper c ∧ (∀ i, T.load c i + 1 ≤ r) ∧
    ∀ F, Model T tip c F → ∀ v, Done (F v) := by
  have eq (i) : univ.filter (fun v => v ≠ T.root ∧ c v = i) = T.edgesOf c i := by
    ext v; rw [edge_iff]; simp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,eq,and_assoc,Core.load]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro all F h v i j
    exact sound T tip c h ∅ (by simp) v i j (by rw [all]; exact mem_univ _)
  intro h
  apply eq_univ_of_forall
  rintro ⟨v,i,j⟩
  exact h _ (is_model T tip c _ (fixed T tip c ∅)) v i j

/-- Computable counterpart of the component identifier in Core.tag. -/
def component {V : Type} {k : ℕ} [DecidableEq V] (T : Core V) (c : V → Fin k) (v : V) (i : Fin k) : V :=
  if _h : v = T.root then v
  else if c v = i then v else component T c (T.up v) i
termination_by T.depth v
decreasing_by exact T.decreases v _h

theorem tag_eq {V : Type} {k : ℕ} [DecidableEq V] (T : Core V) (c : V → Fin k)
    (v : V) (i : Fin k) : component T c v i = T.tag c v i := by
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    rw [component,Core.tag]
    by_cases e : v = T.root
    · simp [e]
    by_cases f : c v = i
    · simp [e,f]
    simp [e,f,ih (T.up v) (T.decreases v e)]

theorem accepted {V X : Type} {k : ℕ} [Fintype V] [Fintype X] [DecidableEq V] (T : Core V) (tip : X → V) (c : V → Fin k)
    [NeZero k] (r : ℕ) (bin : T.Binary tip) (ok : check T tip c r = true) :
    let χ := fun l => component T c (tip l)
    StateBound χ r ∧ Defines T tip χ := by
  obtain ⟨pr,bnd,force⟩ := (check_iff _ _ _ _).mp ok
  have eq : (fun l => component T c (tip l)) = (T.cuts c pr).chars tip := by
    funext l i; exact tag_eq T c _ _
  dsimp only
  rw [eq]
  refine ⟨fun i => (T.state_bound c pr tip i).trans (bnd i),Cuts.defines_of_full _ _ bin ?_⟩
  intro W iW U t R h
  exact force _ (actual pr R bin h)

end SempleSteel.Build

/-! ### 4. Searching one coordinate at a time -/

namespace SempleSteel.Build
open Finset Cert

theorem first_hit {A B : Type} {l : List A} {f : A → Option B} {b : B}
    (h : l.findSome? f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases e : f x with
    | none => rw [e] at h; exact ih h
    | some y => rw [e] at h; exact ⟨x,e.trans h⟩

theorem no_hit {A B : Type} {l : List A} {f : A → Option B}
    (h : l.findSome? f = none) : ∀ a ∈ l, f a = none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases e : f x with
    | none =>
      rw [e] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|r
      · exact e
      exact ih h a r
    | some y => rw [e] at h; contradiction

/-- Depth-first finite search. The recursive call checks assignments
of the remaining coordinates, without building the list of all colourings. -/
def seek (k : ℕ) : (m : ℕ) → ((Fin m → Fin k) → Bool) → Option (Fin m → Fin k)
  | 0, test => if test Fin.elim0 then some Fin.elim0 else none
  | m+1, test => (List.finRange k).findSome? fun a =>
      (seek k m (fun t => test (Fin.cons a t))).map (fun t => Fin.cons a t)

theorem correct {k : ℕ} {m : ℕ} {test : (Fin m → Fin k) → Bool} {f}
    (ok : seek k m test = some f) : test f = true := by
  induction m with
  | zero =>
    rw [seek] at ok
    split at ok
    · cases ok; assumption
    contradiction
  | succ m ih =>
    rw [seek] at ok
    obtain ⟨a,h⟩ := first_hit ok
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih ht

theorem complete {k : ℕ} {m : ℕ} {test : (Fin m → Fin k) → Bool} (f : Fin m → Fin k)
    (ok : test f = true) : seek k m test ≠ none := by
  induction m with
  | zero =>
    have e : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst f; simp [seek,ok]
  | succ m ih =>
    intro bad
    rw [seek] at bad
    have h := no_hit bad (f 0) (List.mem_finRange _)
    have ne := ih (test := fun t => test (Fin.cons (f 0) t)) (Fin.tail f)
      (by rw [Fin.cons_self_tail]; exact ok)
    exact ne (Option.map_eq_none_iff.mp h)

end SempleSteel.Build

/-! ### 5. The explicit construction -/

namespace SempleSteel.Build
open Finset Cert

/-- For numbered internal vertices and any finite label type. A candidate
edge colouring may be supplied as a shortcut. The search is the fallback. -/
def generate {X : Type} {m : ℕ} [Fintype X] (T : Core (Fin m)) (tip : X → Fin m) (r k : ℕ)
    (hint : Option (Fin m → Fin k) := none) : Option (X → Fin k → Fin m) :=
  let test := fun c => check T tip c r
  let chosen := match hint with
    | some f => if test f then some f else seek k m test
    | none => seek k m test
  chosen.map (fun c l => component T c (tip l))

theorem generates {X : Type} {k m : ℕ} [Fintype X] {T : Core (Fin m)} {tip : X → Fin m} {r : ℕ}
    (bin : T.Binary tip) (n : 4 ≤ Fintype.card X) (hr : 2 ≤ r)
    (four : 4 ≤ k) (cap : Fintype.card X - 3 ≤ k*(r-1))
    (hint : Option (Fin m → Fin k)) :
    ∃ χ, generate T tip r k hint = some χ ∧ StateBound χ r ∧ Defines T tip χ := by
  have : NeZero k := ⟨by omega⟩
  let test := fun c : Fin m → Fin k => check T tip c r
  obtain ⟨c,hc⟩ := available bin n four hr cap
  have ne := complete (test:=test) c ((check_iff _ _ _ _).mpr hc)
  obtain ⟨f,u⟩ := Option.ne_none_iff_exists.mp ne
  have e := u.symm
  have yes := accepted T tip f r bin (correct e)
  unfold generate
  change seek k m (fun c => check T tip c r) = some f at e
  cases hint with
  | none => exact ⟨fun l => component T f (tip l),by simp [e],yes⟩
  | some g =>
    by_cases h : check T tip g r = true
    · exact ⟨fun l => component T g (tip l),by simp [h],accepted T tip g r bin h⟩
    exact ⟨fun l => component T f (tip l),by simp [h,e],yes⟩

/-- The executable construction returns the prescribed number of characters
at every size in the unrestricted upper range, with or without a hint. -/
theorem explicit_upper {X : Type} {m : ℕ} [Fintype X] {T : Core (Fin m)} {tip : X → Fin m} {r : ℕ}
    (bin : T.Binary tip) (hr : 2 ≤ r) (n : 3*r+1 ≤ Fintype.card X)
    (hint : Option (Fin m → Fin (target (Fintype.card X) r))) :
    ∃ χ, generate T tip r (target (Fintype.card X) r) hint = some χ ∧
      StateBound χ r ∧ Defines T tip χ := by
  have size : 4 ≤ Fintype.card X := by omega
  have low := target_iff (k:=3) size hr
  exact generates bin size hr (by omega) ((target_iff size hr).mp le_rfl) hint

end SempleSteel.Build
/-! ## E. Equivalence with the statement and the uniform witness -/

namespace SempleSteel

/-- Translate the connected-region argument to the statement's minimal
state subtrees, with no restriction on the competing character families. -/
theorem attains_iff_family {X V : Type} [Fintype X] (T : Core V) (tip : X → V) (r k : ℕ) :
    Attains T tip r k ↔ HasFamily T tip r k := by
  simp only [Attains, HasFamily, Determines, defines_iff]

theorem exact_iff_uniform (n r : ℕ) : ExactAt n r ↔ Uniform n r := by
  constructor
  · intro h X V iX iV T tip e bin
    subst n
    have opt := h X V T tip rfl bin
    exact ⟨(attains_iff_family T tip r _).mp opt.1,
      fun k fam => opt.2 k ((attains_iff_family T tip r k).mpr fam)⟩
  intro h X V iX iV T tip e bin
  subst n
  have opt := h X V T tip rfl bin
  exact ⟨(attains_iff_family T tip r _).mpr opt.1,
    fun k fam => opt.2 k ((attains_iff_family T tip r k).mp fam)⟩

theorem uniform_threshold (r N : ℕ) (hr : 4 ≤ r) :
    (∀ n, N ≤ n → Uniform n r) ↔ 3*r+1 ≤ N := by
  simp only [← exact_iff_uniform]
  exact threshold_iff r N hr

theorem six_state_threshold (N : ℕ) : (∀ n, N ≤ n → Uniform n 6) ↔ 19 ≤ N :=
  uniform_threshold 6 N (by decide)

/-- An inexpensive first guess, particularly for cores numbered along a path.
The checker validates it before use. Completeness is independent of the guess. -/
def cyclicHint (m n r : ℕ) : Fin m → Fin (target n r) :=
  fun v => ⟨v.val % target n r, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A total executable witness. On the promised inputs success follows
from the branch construction and completeness of the finite search. -/
def construct : Constructor := fun X _ m r T tip =>
  (Build.generate T tip r (target (Fintype.card X) r)
    (some (cyclicHint m (Fintype.card X) r))).getD (fun _ _ => T.root)

theorem construct_correct : Correct construct := by
  intro X iX m r T tip hr size bin
  obtain ⟨χ,eq,bound,defn⟩ :=
    Build.explicit_upper (T:=T) (tip:=tip) (r:=r) bin (by omega) size
      (some (cyclicHint m (Fintype.card X) r))
  have h : construct X m r T tip = χ := by
    unfold construct
    rw [eq]; rfl
  rw [h]
  exact ⟨bound,(defines_iff T tip χ).mp defn⟩

end SempleSteel

theorem Bio.semple_steel_threshold_six_states.proof :
    type_of% @_root_.Bio.semple_steel_threshold_six_states.statement :=
  ⟨SempleSteel.uniform_threshold, SempleSteel.construct, SempleSteel.construct_correct⟩
