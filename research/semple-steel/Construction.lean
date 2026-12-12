import SharpThreshold

/-!
# Executable construction for the Semple–Steel upper range

`SempleSteel.Build.generate` uses a proposed colouring if supplied and
verified. Otherwise it searches the finite space of edge colourings.
`explicit_upper` proves success and correctness for every admissible input.
The fallback is exponential. No bound on running time is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## 1. The certificate survives a change of root -/

namespace SempleSteel.Build
open Finset Cert

variable {V X : Type} {k : ℕ}
variable {T U : Core V} {tip : X → V} {c : V → Fin k}

theorem owner_flip {x y : V} (h : T.Adj x y) : T.owner x y = T.owner y x := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [T.owner_child n,T.owner_down (show T.Child (T.up x) x from ⟨n,rfl⟩)]
  rw [T.owner_child n,T.owner_down (show T.Child (T.up y) y from ⟨n,rfl⟩)]

theorem reverseLink {i : Fin k} {A B : Bag (Fin k)} (h : Link i A B) : Link i B A := by
  refine ⟨fun x y a b => (h.same _ _ a b).symm,?_⟩
  intro x y a b p q r s
  exact (h.same _ _ a b).mp (h.bridge _ _ a b r s p q)

theorem along {F} (m : Model T tip c F) {x y} (adj : T.Adj x y) :
    Link (c (T.owner x y)) (F x) (F y) := by
  rcases adj with ⟨n,rfl⟩|h
  · rw [T.owner_child n]; exact reverseLink (m.edge ⟨n,rfl⟩)
  rw [T.owner_down h]; exact m.edge h

def transport (U T : Core V) (c : V → Fin k) (x : V) := c (U.owner x (T.up x))

theorem same_colour (adj : ∀ x y, U.Adj x y ↔ T.Adj x y) (c : V → Fin k)
    {x y : V} (e : T.Adj x y) :
    transport U T c (T.owner x y) = c (U.owner x y) := by
  unfold transport
  rcases (T.owner_spec e).2 with ⟨a,b⟩|⟨a,b⟩
  · rw [b,a]
  rw [b,a,owner_flip ((adj _ _).mpr e)]

theorem carry (adj : ∀ x y, U.Adj x y ↔ T.Adj x y) {F}
    (m : Model T tip (transport U T c) F) : Model U tip c F := by
  refine ⟨m.laws,m.leaf,?_⟩
  intro x y e
  have a := (adj _ _).mp (U.child_adj e)
  have h := along m a
  rw [same_colour adj _ a,U.owner_down e] at h
  exact h

theorem edge_iff {C : Type} [Fintype V] {d : V → C} {i : C} {x : V} :
    x ∈ T.edgesOf d i ↔ x ≠ T.root ∧ d x = i := by
  classical
  simp [Core.edgesOf]

theorem bounded [Fintype V] (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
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

theorem book_exists (four : 4 ≤ k) : Nonempty (Book (Fin k)) := by
  by_cases h : 6 ≤ k
  · exact ⟨Wide.book (by rw [Fintype.card_fin]; omega)⟩
  rcases (by omega : k = 4 ∨ k = 5) with rfl|rfl
  · exact ⟨Cert.four⟩
  exact ⟨Cert.five⟩

theorem available [Fintype V] [Fintype X] {r : ℕ}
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

/-! ## 2. Propagating pair intersections to a fixed point -/

namespace SempleSteel.Build
open Finset Cert

variable {V X : Type} {k : ℕ}
variable [Fintype V] [Fintype X] [DecidableEq V]
variable (T : Core V) (tip : X → V) (c : V → Fin k)

abbrev Facts (V : Type) (k : ℕ) := Finset (V × Fin k × Fin k)

def infer (B : Facts V k) (x : V) (i j : Fin k) : Prop :=
  (x,i,j) ∈ B ∨ i = j ∨ (x,j,i) ∈ B ∨ (∃ l, tip l = x) ∨
  ∃ y, T.Adj x y ∧
    let a := c (T.owner x y)
    i ≠ a ∧ j ≠ a ∧ ((y,i,j) ∈ B ∨
      ((x,a,i) ∈ B ∧ (x,a,j) ∈ B ∧ (y,a,i) ∈ B ∧ (y,a,j) ∈ B))

instance (B : Facts V k) (x : V) (i j : Fin k) : Decidable (infer T tip c B x i j) := by
  unfold infer Core.Adj
  exact inferInstance

def step (B : Facts V k) : Facts V k :=
  univ.filter fun z => infer T tip c B z.1 z.2.1 z.2.2

theorem step_iff {B : Facts V k} {x : V} {i j : Fin k} :
    (x,i,j) ∈ step T tip c B ↔ infer T tip c B x i j := by simp [step]

theorem grows (B : Facts V k) : B ⊆ step T tip c B := by
  rintro ⟨x,i,j⟩ h; exact (step_iff _ _ _).mpr (.inl h)

def close (B : Facts V k) : Facts V k :=
  if _h : step T tip c B = B then B else close (step T tip c B)
termination_by Fintype.card (V × Fin k × Fin k) - B.card
decreasing_by
  have s : B ⊂ step T tip c B := (grows T tip c B).ssubset_of_ne (Ne.symm _h)
  have l := card_lt_card s
  have u := card_le_univ (step T tip c B)
  omega

theorem fixed (B : Facts V k) :
    step T tip c (close T tip c B) = close T tip c B := by
  induction B using close.induct T tip c with
  | case1 B h => rw [close,dif_pos h]; exact h
  | case2 B h ih => rw [close,dif_neg h]; exact ih

theorem is_model (B : Facts V k) (h : step T tip c B = B) :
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

theorem sound {F} (m : Model T tip c F) (B : Facts V k)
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

/-! ## 3. Checking a colouring and reading out the states -/

namespace SempleSteel.Build
open Finset Cert

variable {V X : Type} {k : ℕ}
variable [Fintype V] [Fintype X] [DecidableEq V]
variable (T : Core V) (tip : X → V) (c : V → Fin k)

def check (r : ℕ) : Bool :=
  @decide (T.Proper c) (by unfold Core.Proper Core.Adj; infer_instance) &&
    decide (∀ i, (univ.filter (fun v => v ≠ T.root ∧ c v = i)).card + 1 ≤ r) &&
    decide (close T tip c ∅ = univ)

theorem check_iff (r : ℕ) : check T tip c r = true ↔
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
def component (v : V) (i : Fin k) : V :=
  if _h : v = T.root then v
  else if c v = i then v else component (T.up v) i
termination_by T.depth v
decreasing_by exact T.decreases v _h

omit [Fintype V] in
theorem tag_eq (v : V) (i : Fin k) : component T c v i = T.tag c v i := by
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    rw [component,Core.tag]
    by_cases e : v = T.root
    · simp [e]
    by_cases f : c v = i
    · simp [e,f]
    simp [e,f,ih (T.up v) (T.decreases v e)]

theorem accepted [NeZero k] (r : ℕ) (bin : T.Binary tip) (ok : check T tip c r = true) :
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

/-! ## 4. Searching one coordinate at a time -/

namespace SempleSteel.Build
open Finset Cert

variable {V X : Type} {k : ℕ}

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

theorem correct {m : ℕ} {test : (Fin m → Fin k) → Bool} {f}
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

theorem complete {m : ℕ} {test : (Fin m → Fin k) → Bool} (f : Fin m → Fin k)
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

/-! ## 5. The explicit construction -/

namespace SempleSteel.Build
open Finset Cert

variable {V X : Type} {k : ℕ}
variable {m : ℕ} [Fintype X]

/-- For numbered internal vertices and any finite label type. A candidate
edge colouring may be supplied as a shortcut. The search is the fallback. -/
def generate (T : Core (Fin m)) (tip : X → Fin m) (r k : ℕ)
    (hint : Option (Fin m → Fin k) := none) : Option (X → Fin k → Fin m) :=
  let test := fun c => check T tip c r
  let chosen := match hint with
    | some f => if test f then some f else seek k m test
    | none => seek k m test
  chosen.map (fun c l => component T c (tip l))

variable {T : Core (Fin m)} {tip : X → Fin m} {r : ℕ}

theorem generates (bin : T.Binary tip) (n : 4 ≤ Fintype.card X) (hr : 2 ≤ r)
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
theorem explicit_upper (bin : T.Binary tip) (hr : 2 ≤ r) (n : 3*r+1 ≤ Fintype.card X)
    (hint : Option (Fin m → Fin (target (Fintype.card X) r))) :
    ∃ χ, generate T tip r (target (Fintype.card X) r) hint = some χ ∧
      StateBound χ r ∧ Defines T tip χ := by
  have size : 4 ≤ Fintype.card X := by omega
  have low := target_iff (k:=3) size hr
  exact generates bin size hr (by omega) ((target_iff size hr).mp le_rfl) hint

#print axioms explicit_upper
end SempleSteel.Build
