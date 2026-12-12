import SempleSteel
import Finite

/-!
# The upper bound for the Semple–Steel threshold

`sharp_upper` proves the exact minimum on every binary tree with at least
3r + 1 leaves. It uses the concrete tables for four and five colours and
a uniform construction for all larger palettes. The only remaining part
of `SharpThreshold` is isolated by `sharp_iff_obstruction`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## 1. Moving the internal root to a cherry -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core
variable {X V : Type} (T : Core V)

/-- Reverse the single edge from the old root to a child. -/
def turn (x : V) (h : T.Child T.root x) : Core V where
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

theorem turn_adj (x : V) (h : T.Child T.root x) (u v : V) :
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

theorem reroot (v : V) : ∃ U : Core V, U.root = v ∧ ∀ x y, U.Adj x y ↔ T.Adj x y := by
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

variable {T} {U : Core V}

theorem switch_convex (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
    {P : V → Prop} (h : U.Convex P) : T.Convex P := by
  refine T.joined_convex ?_
  intro x y p q
  have go {a b} (path : U.Within P a b) : T.Within P a b := by
    induction path with
    | stay pa => exact .stay pa
    | next _ e pb ih => exact .next ih ((adj _ _).mp e) pb
  exact go (U.convex_joined h p q)

theorem switch_attains [Fintype X] (tip : X → V) {r k : ℕ}
    (adj : ∀ x y, U.Adj x y ↔ T.Adj x y)
    (h : Attains U tip r k) : Attains T tip r k := by
  obtain ⟨S,f,s,⟨R,valid⟩,unique⟩ := h
  let R' : Regions T (Fin k) S := ⟨R.has,fun i t => switch_convex adj (R.convex i t),
    fun _ _ _ _ a b => R.unique a b⟩
  refine ⟨S,f,s,⟨R',valid⟩,?_⟩
  intro W iW B g b d
  obtain ⟨e,h₁,h₂⟩ := unique W B g b d
  exact ⟨e,fun x y => (adj _ _).symm.trans (h₁ x y),h₂⟩

variable [Fintype X] [Fintype V] {tip : X → V}

theorem orient (b : T.Binary tip) (hn : 4 ≤ Fintype.card X) :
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

/-! ## 2. A fork with zero, one or two internal children -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Core
variable {X V : Type} (T : Core V)
variable [Fintype V]

def branch : Option V → Finset V
  | none => ∅
  | some x => univ.filter (T.Below x)

@[simp] theorem branch_some {x y : V} : y ∈ T.branch (some x) ↔ T.Below x y := by
  simp [branch]

omit [Fintype V] in
theorem under {x y : V} (xy : T.Below x y) : T.depth x ≤ T.depth y := by
  induction xy with
  | here => exact le_rfl
  | down _ p ih => exact ih.trans (T.child_step p).le

omit [Fintype V] in
theorem child_under {v x y : V} (e : T.Child v x) (p : T.Below x y) :
    T.Below v y := by
  induction p with
  | here => exact .down .here e
  | down _ h ih => exact .down ih h

omit [Fintype V] in
theorem first_child {x y : V} (p : T.Below x y) :
    y = x ∨ ∃ z, T.Child x z ∧ T.Below z y := by
  induction p with
  | here => exact Or.inl rfl
  | @down u w _ e ih =>
    right
    rcases ih with rfl | ⟨z,h,b⟩
    · exact ⟨w,e,.here⟩
    exact ⟨z,h,.down b e⟩

omit [Fintype V] in
theorem siblings_apart {v x y z : V} (a : T.Child v x) (b : T.Child v y)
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

omit [Fintype V] in
theorem from_root (y : V) : T.Below T.root y := by
  induction y using WellFounded.induction (measure T.depth).wf with
  | h y ih =>
    by_cases nr : y = T.root
    · subst y; exact .here
    exact .down (ih _ (T.decreases _ nr)) ⟨nr,rfl⟩

theorem single_branch {z : V} (kids : T.kids T.root = {z}) :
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
structure Fork (v : V) (l r : Option V) : Prop where
  ids : ∀ y, T.Child v y ↔ l = some y ∨ r = some y
  sep : ∀ y, l = some y → r ≠ some y

variable {T} {v : V} {l r : Option V}

omit [Fintype V] in
theorem Fork.swap (h : T.Fork v l r) : T.Fork v r l :=
  ⟨fun y => (h.ids y).trans or_comm, fun _ h₁ h₂ => h.sep _ h₂ h₁⟩

theorem Fork.fresh (h : T.Fork v l r) : v ∉ T.branch l := by
  cases l with
  | none => simp [branch]
  | some x =>
    intro p
    exact (T.child_step ((h.ids x).mpr (.inl rfl))).not_ge (T.under (T.branch_some.mp p))

theorem Fork.apart (h : T.Fork v l r) : Disjoint (T.branch l) (T.branch r) := by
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

theorem Fork.union (h : T.Fork v l r) :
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

variable [Fintype X] {tip : X → V}

theorem Fork.anchor (h : T.Fork v l r) (bin : T.Binary tip) (empty : l = none) :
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

theorem fork_exists (bin : T.Binary tip) (nr : v ≠ T.root) : ∃ a b, T.Fork v a b := by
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

/-! ## 3. Local reconstruction messages -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert
variable {C : Type}

abbrev Bag (C : Type) := C → C → Prop

def Done (F : Bag C) := ∀ i j, F i j
def Shared (p : C) (F : Bag C) := ∀ i j, i ≠ p → j ≠ p → F i j

structure Laws (F : Bag C) : Prop where
  refl : ∀ i, F i i
  symm : ∀ {i j}, F i j → F j i

structure Link (a : C) (F G : Bag C) : Prop where
  same : ∀ i j, i ≠ a → j ≠ a → (F i j ↔ G i j)
  bridge : ∀ i j, i ≠ a → j ≠ a → F a i → F a j → G a i → G a j → F i j

/-- A stem colour when nonempty, residual loads, and pairs not guaranteed
by the upwards proof. All three refer to the same palette. -/
structure Sig (C : Type) where
  stem : Option C
  load : C → ℕ
  hole : Bag C

def blank (C : Type) : Sig C := ⟨none,fun _ => 0,fun _ _ => False⟩

def Gives (M : Bag C) (p : C) (G : Bag C) :=
  (∀ i j, ¬M i j → G i j) ∧ (Shared p G → Done G)

def Sees (s : Sig C) (F : Bag C) : Prop :=
  match s.stem with
  | none => Done F
  | some a => ∃ G, Link a F G ∧ Gives s.hole a G

structure Join (a b w : Sig C) (p : C) : Prop where
  top : w.stem = some p
  left : a.stem ≠ some p
  right : b.stem ≠ some p
  diff : ∀ i, a.stem = some i → b.stem ≠ some i
  count : ∃ d : ℕ, ∀ i, a.load i + b.load i + (if i = p then 1 else 0) = w.load i + d
  forces : ∀ F, Laws F → Sees a F → Sees b F → Gives w.hole p F

def pull (s : C ≃ C) (F : Bag C) : Bag C := fun i j => F (s i) (s j)

def rename (s : C ≃ C) (a : Sig C) : Sig C :=
  ⟨a.stem.map s, fun i => a.load (s.symm i), pull s.symm a.hole⟩

variable {a b w : Sig C} {p : C} {F : Bag C}

theorem see_pull (s : C ≃ C) (h : Sees (rename s a) F) : Sees a (pull s F) := by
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

theorem Join.renameAll (r : Join a b w p) (s : C ≃ C) :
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

theorem Join.swap (r : Join a b w p) : Join b a w p := by
  obtain ⟨d,h⟩ := r.count
  exact ⟨r.top,r.right,r.left,fun i hb ha => r.diff i ha hb,
    ⟨d,fun i => by rw [Nat.add_comm (b.load i)]; exact h i⟩,
    fun F l y x => r.forces F l x y⟩

end Cert
end
end SempleSteel

/-! ## 4. Realising a message on a branch -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert
variable {C : Type}

structure Model {X V : Type} (T : Core V) (tip : X → V) (d : V → C)
    (F : V → Bag C) : Prop where
  laws : ∀ v, Laws (F v)
  leaf : ∀ l, Done (F (tip l))
  edge : ∀ ⦃v y⦄, T.Child v y → Link (d y) (F v) (F y)

def Local {V : Type} (T : Core V) (d : V → C) (x : V) :=
  ∀ y z, T.Adj x y → T.Adj x z → d (T.owner x y) = d (T.owner x z) → y = z

variable {X V : Type} {T : Core V} {tip : X → V} {c : V → C}
    {v : V} {l r : Option V} {a b w : Sig C} {p : C}
variable [Fintype V]

/-- Once these colours have been fixed on this branch, both passes of
the proof work for any extension of the colouring to the rest of the tree. -/
structure Valid (T : Core V) (tip : X → V) (l : Option V) (a : Sig C)
    (d : V → C) : Prop where
  top : a.stem = l.map d
  proper : ∀ x ∈ T.branch l, Local T d x
  passes : ∀ F, Model T tip d F → ∀ y, l = some y →
    (∀ i j, ¬a.hole i j → F y i j) ∧
    (Shared (d y) (F y) → ∀ x ∈ T.branch l, Done (F x))

def Real (T : Core V) (tip : X → V) (l : Option V) (a : Sig C) : Prop :=
  ∃ (f : V → C) (n : ℕ),
    (∀ i, ((T.branch l).filter (fun z => f z = i)).card = a.load i + n) ∧
    ∀ d, (∀ x ∈ T.branch l, d x = f x) → Valid T tip l a d

theorem Real.leaf [Nonempty C] : Real T tip none (blank C) := by
  obtain ⟨i⟩ := ‹Nonempty C›
  refine ⟨fun _ => i,0,by simp [Core.branch,blank],fun d _ => ⟨rfl,?_,?_⟩⟩
  · simp [Core.branch]
  intro F _ y e
  contradiction

theorem Valid.seen [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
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

theorem Valid.finish (h : T.Fork v l r) (e : Valid T tip l a c) {F}
    (m : Model T tip c F) (d : Done (F v)) : ∀ x ∈ T.branch l, Done (F x) := by
  cases l with
  | none => simp [Core.branch]
  | some y =>
    have link := m.edge ((h.ids y).mpr (.inl rfl))
    exact (e.passes F m y rfl).2 (fun i j a b => (link.same i j a b).mp (d _ _))

theorem Valid.join [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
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

theorem Real.join [Fintype X] (bin : T.Binary tip) (h : T.Fork v l r)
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

/-! ## 5. Soundness of a closed collection of rows -/

namespace SempleSteel
open Finset
open scoped Classical
noncomputable section
namespace Cert
variable {C : Type}
variable {X V : Type} {T : Core V} {tip : X → V}

/-- A row consists of alternative signatures, each achievable. -/
abbrev Row (C : Type) := Sig C → Prop

def Makes (A B : Row C) (w : Sig C) : Prop :=
  ∃ a b, A a ∧ B b ∧ ∃ (s t : C ≃ C) (p : C), Join (rename s a) (rename t b) w p

structure Book (C : Type) where
  rows : Row C → Prop
  leaf : rows (fun a => a = blank C)
  balanced : ∀ A, rows A → ∃ w, A w ∧ ∀ i, w.load i ≤ 1
  combine : ∀ A B, rows A → rows B → ∃ D, rows D ∧ ∀ w, D w → Makes A B w

variable [Fintype V] [Fintype X] [Nonempty C]

omit [Nonempty C] in
theorem rename_twice (s t : C ≃ C) (a : Sig C) :
    rename s (rename t a) = rename (t.trans s) a := by
  unfold rename
  simp only [Option.map_map]
  rfl

theorem assign (bin : T.Binary tip) (book : Book C) (o : Option V)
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

omit [Nonempty C] in
theorem actual {W : Type} [Fintype W] {U : Core W} {c : V → C}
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

omit [Nonempty C] in
theorem single_root {z : V} (kids : T.kids T.root = {z}) (bin : T.Binary tip) :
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

variable [Fintype C]

omit [Fintype C] in
theorem rooted_model (book : Book C) (bin : T.Binary tip) {z : V}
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

theorem rooted (book : Book C) (bin : T.Binary tip) {z : V}
    (kids : T.kids T.root = {z}) :
    ∃ (c : V → C) (pr : T.Proper c),
      T.Equitable c ∧ Defines T tip ((T.cuts c pr).chars tip) := by
  obtain ⟨c,pr,bal,force⟩ := rooted_model book bin kids
  refine ⟨c,pr,bal,Cuts.defines_of_full _ _ bin ?_⟩
  intro W iW U t R h
  exact force _ (actual pr R bin h)

theorem book_attains {k r : ℕ} (book : Book (Fin k)) (pos : 0 < k)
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

/-! ## 6. Propagation of intersection facts -/

namespace SempleSteel.Cert
namespace Check
variable {k : ℕ}
abbrev K (k : ℕ) := Fin k

/-- A Boolean interface to a semantic signature. -/
structure Code (k : ℕ) where
  stem : Option (K k)
  mass : K k → ℕ
  hole : K k → K k → Bool

def decode (a : Code k) : Sig (K k) := ⟨a.stem,a.mass,fun i j => a.hole i j = true⟩

abbrev Missing (k : ℕ) := List (K k × K k)

def Covers (F : Bag (K k)) (m : Missing k) : Prop :=
  ∀ i j, (i,j) ∉ m → F i j

def shared (a : K k) (ij : K k × K k) : Bool :=
  ij.1 != a && ij.2 != a

def initial (a b : Code k) (x y : K k) : Missing k :=
  ((List.finRange k).flatMap (fun i => (List.finRange k).map (fun j => (i,j)))).filter
    (fun e => (!shared x e || a.hole e.1 e.2) && (!shared y e || b.hole e.1 e.2))

def infer (a : Code k) (x : K k) (m : Missing k) (e : K k × K k) : Bool :=
  shared x e && !m.contains (x,e.1) && !m.contains (x,e.2) &&
    (m.all (fun d => !shared x d) || (!a.hole x e.1 && !a.hole x e.2))

def close (a b : Code k) (x y : K k) : ℕ → Missing k → Missing k
  | 0,m => m
  | n+1,m =>
    let t := m.filter fun e => !(infer a x m e || infer b y m e)
    if t.length = m.length then m else close a b x y n t

def CheckFacts (a b w : Code k) (p : K k) : Bool :=
  match a.stem, b.stem with
  | some x, some y =>
    let m := initial a b x y
    (close a b x y 6 m).all (fun e => w.hole e.1 e.2) &&
      (close a b x y 6 (m.filter (fun e => !shared p e))).isEmpty
  | _,_ => true

variable {F : Bag (K k)} {a b w : Code k} {x y p : K k} {m : Missing k}

theorem can_read (h : Sees (decode a) F) (e : a.stem = some x) :
    ∃ G, Link x F G ∧ Gives (decode a).hole x G := by
  unfold Sees decode at h
  simp only [e] at h
  exact h

theorem first (sa : Sees (decode a) F) (ea : a.stem = some x)
    {i j} (bad : ¬F i j) : (!shared x (i,j) || a.hole i j) = true := by
  obtain ⟨G,L,h,_⟩ := can_read sa ea
  by_contra no
  simp [shared] at no
  exact bad ((L.same i j no.1.1 no.1.2).mpr (h _ _ (by simp [decode,no.2])))

theorem start (sa : Sees (decode a) F) (sb : Sees (decode b) F)
    (ea : a.stem = some x) (eb : b.stem = some y) : Covers F (initial a b x y) := by
  intro i j absent
  by_contra bad
  apply absent
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_finRange _,rfl⟩⟩, Bool.and_eq_true_iff.mpr ⟨first sa ea bad,first sb eb bad⟩⟩

theorem derive (sa : Sees (decode a) F) (ea : a.stem = some x)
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

theorem steps (sa : Sees (decode a) F) (sb : Sees (decode b) F)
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

theorem facts (test : CheckFacts a b w p = true)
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

/-! ## 7. From Boolean tests to branch messages -/

namespace SempleSteel.Cert
namespace Check
variable {k : ℕ}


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

variable [NeZero k]

def raw (k : ℕ) [NeZero k] (w : Profile) : Code k where
  stem := if w.1.isEmpty then none else some 0
  mass i := w.1[i.val]?.getD 0
  hole i j := w.2.contains (min i.val j.val,max i.val j.val)

def items (r : RowData) : RowData := if r.isEmpty then [([],[])] else r

def meaning (k : ℕ) [NeZero k] (r : RowData) : Row (K k) :=
  fun a => ∃ x ∈ items r, decode (raw k x) = a

def perm (s : List ℕ) (i : K k) : K k :=
  if s.isEmpty then i else Fin.ofNat k (s[i.val]?.getD 0)
def inv (s : List ℕ) (i : K k) : K k :=
  if s.isEmpty then i else Fin.ofNat k (s.idxOf i.val)

def isPerm (k : ℕ) [NeZero k] (s : List ℕ) :=
  (List.finRange k).all fun i => (inv s (perm s i) == i && perm s (inv s i) == i)

def asEquiv (s : List ℕ) (h : isPerm k s = true) : K k ≃ K k where
  toFun := perm s
  invFun := inv s
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (List.mem_finRange i))).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (List.mem_finRange i))).2

def recolour (s : List ℕ) (u : Code k) : Code k :=
  ⟨u.stem.map (perm s), fun i => u.mass (inv s i),fun i j => u.hole (inv s i) (inv s j)⟩

theorem recolour_ok (s : List ℕ) (h : isPerm k s = true) (u : Code k) :
    decode (recolour s u) = rename (asEquiv s h) (decode u) := rfl

def fits (a b w : Code k) : Bool :=
  let count (i : K k) := a.mass i + b.mass i + (if i = 0 then 1 else 0)
  let d := count 0 - w.mass 0
  (w.stem == some 0) && (a.stem != some 0) && (b.stem != some 0) &&
    (a.stem.isNone || a.stem != b.stem) &&
    (List.finRange k).all (fun i => count i == w.mass i + d) &&
    CheckFacts a b w 0

theorem fits_sound {a b w : Code k} (h : fits a b w = true) :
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

theorem trial_sound {a b : RowData} {w : Profile} {xy : Choice × Choice}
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

/-! ## 8. Checking the finite tables -/

namespace SempleSteel.Cert
namespace Check
variable {k : ℕ}
variable [NeZero k]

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

theorem meaning_nil : meaning k [] = fun a => a = blank (K k) := by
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

omit [NeZero k] in
theorem makes_flip {A B : Row (K k)} {w} (h : Makes A B w) : Makes B A w := by
  obtain ⟨a,b,l,r,s,t,p,g⟩ := h
  exact ⟨b,a,r,l,t,s,p,g.swap⟩

def bookOf (rs : List RowData) (rules : List Rule) (ok : test k rs rules = true) : Book (K k) := by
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

/-! ## 9. Four and five characters -/

namespace SempleSteel.Cert
open EquitableBranches

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem four_checked : Check.test 4 rows4 rules4 = true := by decide +kernel
theorem five_checked : Check.test 5 rows5 rules5 = true := by decide +kernel

def four : Book (Fin 4) := Check.bookOf _ _ four_checked
def five : Book (Fin 5) := Check.bookOf _ _ five_checked

variable {X V : Type} [Fintype X] [Fintype V] {T : Core V} {tip : X → V}

theorem small_attains {r k : ℕ} (hr : 2 ≤ r) (bin : T.Binary tip)
    (n : 4 ≤ Fintype.card X) (kr : k = 4 ∨ k = 5)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) : Attains T tip r k := by
  rcases kr with rfl | rfl
  · exact book_attains four (by decide) hr bin n cap
  exact book_attains five (by decide) hr bin n cap

#print axioms small_attains
end SempleSteel.Cert

/-! ## 10. Reserving a sibling colour -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section
variable {C : Type}

/-- A branch may be asked to leave all pairs touching either its incoming
colour p or one designated sibling colour t available from below. -/
def bit (H : Finset C) (i : C) : ℕ := if i ∈ H then 1 else 0

def pattern (H : Finset C) (p t : C) : Sig C :=
  ⟨some p, bit H, fun i j => i ≠ p ∧ j ≠ p ∧ i ≠ t ∧ j ≠ t⟩

structure Request (H : Finset C) (p t : C) : Prop where
  ne : p ≠ t
  top : H.card ≠ 0 → p ∈ H
  reserve : t ∈ H → 4 ≤ H.card

def row (C : Type) (n : ℕ) : Row C := fun w =>
  ∃ H : Finset C, ∃ p t, H.card = n ∧ Request H p t ∧ w = pattern H p t

def single (C : Type) : Row C := fun a => a = blank C

def Offers (n : ℕ) (A : Row C) :=
  ∀ H : Finset C, ∀ x y, H.card = n → Request H x y →
  ∃ a, A a ∧ (a = pattern H x y ∨ (a = blank C ∧ H = ∅))

theorem offer_row (n : ℕ) : Offers n (row C n) :=
  fun H x y eq r => ⟨_,⟨H,x,y,eq,r,rfl⟩,Or.inl rfl⟩

theorem offer_leaf : Offers 0 (single C) :=
  fun _ _ _ eq _ => ⟨_,rfl,Or.inr ⟨rfl,card_eq_zero.mp eq⟩⟩

variable {A B H : Finset C} {p t x y : C} {a b : Sig C}

theorem contacts {F : Bag C} (view : Sees (pattern A x y) F) :
    ∀ i, i ≠ x → y ≠ x → F y i := by
  change ∃ G, Link x F G ∧ Gives _ x G at view
  obtain ⟨G,l,h,_⟩ := view
  exact fun i n m => (l.same y i m n).mpr (h _ _ (fun q => q.2.2.1 rfl))

theorem force {F : Bag C} (fl : Laws F)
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

def Layout (m n : ℕ) (H : Finset C) (p t : C) :=
  ∃ A B : Finset C, ∃ x y, A.card = m ∧ B.card = n ∧ Request A x y ∧ Request B y x ∧
    x ≠ p ∧ y ≠ p ∧ x ≠ t ∧ y ≠ t ∧
    ∃ d : ℕ, ∀ i, bit A i + bit B i + (if i = p then 1 else 0) = bit H i + d

theorem mass (a : Sig C) (h : a = pattern A x y ∨ (a = blank C ∧ A = ∅)) :
    a.load = bit A := by
  rcases h with rfl | ⟨rfl,rfl⟩
  · rfl
  funext i
  simp [bit,blank]

theorem make {m n : ℕ} {P Q : Row C} (l : Offers m P) (r : Offers n Q)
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

/-! ## 11. Splitting the high colours between branches -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section
variable {C : Type}
variable {m n : ℕ} {D : Finset C} {p t : C}

theorem apart_two (S : Finset C) (t : C) (size : 2 ≤ S.card) (special : t ∈ S → 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ≠ t ∧ y ≠ t := by
  have two : 1 < (S.erase t).card := by
    by_cases h : t ∈ S
    · rw [card_erase_of_mem h]; have := special h; omega
    rw [erase_eq_of_notMem h]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  exact ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,ne,
    (mem_erase.mp hx).1,(mem_erase.mp hy).1⟩

structure Split (D A B : Finset C) (m n : ℕ) : Prop where
  left : A.card = m
  right : B.card = n
  xor : ∀ i, bit A i + bit B i = bit D i

theorem divide {x y : C} (size : D.card = m+n) (hm : 0 < m) (hn : 0 < n)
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

def Spread (m n : ℕ) (D : Finset C) (p t : C) :=
  ∃ A B : Finset C, ∃ x y, Split D A B m n ∧ Request A x y ∧ Request B y x ∧
    x ≠ p ∧ y ≠ p ∧ x ≠ t ∧ y ≠ t

theorem Spread.swap (h : Spread m n D p t) : Spread n m D p t := by
  obtain ⟨A,B,x,y,d,l,r,xp,yp,xt,yt⟩ := h
  exact ⟨B,A,y,x,⟨d.right,d.left,fun i => (Nat.add_comm _ _).trans (d.xor i)⟩,
    r,l,yp,xp,yt,xt⟩

variable [Fintype C]

theorem one_side (big : 6 ≤ Fintype.card C) (np : p ∉ D)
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

theorem spread (big : 6 ≤ Fintype.card C) (size : D.card = m+n)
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

/-! ## 12. Distributing loads in all three cases -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section
variable {C : Type}
variable [Fintype C] {m n : ℕ} {H : Finset C} {p t : C}

/-- When the two high sets must overlap, partition the colours missing
from exactly one child. If there are too few, take both stems in the overlap. -/
theorem gaps (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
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

theorem overflow (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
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

theorem layout (big : 6 ≤ Fintype.card C) (hm : m < Fintype.card C) (hn : n < Fintype.card C)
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

/-! ## 13. Six or more characters -/

namespace SempleSteel.Cert.Wide
open Finset
open scoped Classical
noncomputable section
variable {C : Type}
variable [Fintype C]

def member (A : Row C) := A = single C ∨ ∃ n, n < Fintype.card C ∧ A = row C n

theorem offered (big : 6 ≤ Fintype.card C) {A : Row C} (h : member A) :
    ∃ m, m < Fintype.card C ∧ Offers m A := by
  rcases h with rfl | ⟨m,hm,rfl⟩
  · exact ⟨0,by omega,offer_leaf⟩
  exact ⟨m,hm,offer_row m⟩

def book (big : 6 ≤ Fintype.card C) : Book C where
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

/-! ## 14. The unrestricted upper bound -/

namespace SempleSteel

variable {X V : Type} [Fintype X] [Fintype V] {T : Core V} {tip : X → V}

/-- No upper limit on the number of edges, characters or states. -/
theorem palette_attains {k r : ℕ} (four : 4 ≤ k) (hr : 2 ≤ r)
    (bin : T.Binary tip) (n : 4 ≤ Fintype.card X)
    (cap : Fintype.card X - 3 ≤ k*(r-1)) : Attains T tip r k := by
  by_cases small : k ≤ 5
  · exact Cert.small_attains hr bin n (by omega) cap
  exact Cert.book_attains (Cert.Wide.book (by rw [Fintype.card_fin]; omega))
    (by omega) hr bin n cap

theorem remaining_proved (U : Core V) (t : X → V) : Remaining U t := by
  intro r k hr hn four _ eq bin
  have n : 4 ≤ Fintype.card X := by omega
  exact palette_attains four (by omega) bin n ((target_iff n (by omega : 2 ≤ r)).mp eq.le)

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

#print axioms palette_attains
#print axioms remaining_proved
#print axioms sharp_upper
#print axioms sharp_iff_obstruction

end SempleSteel
