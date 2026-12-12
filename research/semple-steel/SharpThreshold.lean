import SharpUpper
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# The sharp threshold for defining binary phylogenetic trees

We give a direct proof of the obstruction at 3r leaves. The known
snowflake obstruction is due to Huber, Linz, Moulton and Semple.
We need only one family of examples. The proof uses no bound on the
number of states in the three characters.

Together with `sharp_upper` this proves `SempleSteel.SharpThreshold`.
See Lean.md for the model, scope and references.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## 1. The internal snowflake with a chain of arbitrary length -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 3
abbrev Port := I × Bool
abbrev Outside (d : ℕ) := Port ⊕ Fin d
abbrev V (d : ℕ) := Option I ⊕ Outside d

variable {d : ℕ}
abbrev hub : V d := .inl none
abbrev joint (j : I) : V d := .inl (some j)
abbrev port (p : Port) : V d := .inr (.inl p)
abbrev tail (i : Fin d) : V d := .inr (.inr i)

def old : Port → I := Prod.fst
def prev (i : Fin d) : Outside d :=
  if i.val = 0 then .inl (0,false) else .inr ⟨i.val-1,by omega⟩

def height : V d → ℕ
  | .inl none => 0
  | .inl (some _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr i) => i.val + 3

theorem prev_height (i : Fin d) : height (.inr (prev i)) = i.val + 2 := by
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

variable {a : Port → I}

theorem hub_iff (v : V d) :
    (tree d a).Adj hub v ↔ ∃ j, v = joint j := by
  rcases v with (_|(_|_))
  · rename_i o; cases o <;> simp [Core.Adj,tree,hub,joint]
  · simp [Core.Adj,tree,hub,joint]
  simp [Core.Adj,tree,hub,joint]

theorem joint_iff (j : I) (v : V d) :
    (tree d a).Adj (joint j) v ↔ v = hub ∨ ∃ p, v = port p ∧ a p = j := by
  rcases v with (_|(_|_))
  · rename_i o; cases o <;> simp [Core.Adj,tree,hub,joint,port]
  · simp [Core.Adj,tree,hub,joint,port]
  simp [Core.Adj,tree,hub,joint,port]

def deg (T : Core (V d)) (v : V d) := (univ.filter (T.Adj v)).card

theorem hub_deg : deg (tree d a) hub = 3 := by
  unfold deg
  have eq : univ.filter ((tree d a).Adj hub) = univ.image joint := by
    ext v; simp [hub_iff,eq_comm]
  rw [eq,card_image_of_injective _ (by intro i j eq; simpa [joint] using eq),card_univ]
  exact Fintype.card_fin _

theorem joint_deg (pair : Paired a) (j : I) : deg (tree d a) (joint j) = 3 := by
  obtain ⟨p,q,ne,e⟩ := pair j
  have eq : univ.filter ((tree d a).Adj (joint j)) = {hub,port p,port q} := by
    ext v; simp [joint_iff,e,and_or_left,exists_or]
  unfold deg
  rw [eq]; simp [hub,port,ne]

end
end SempleSteel.Snow

/-! ## 2. Completing the binary tree with labelled leaves -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {a : Port → I}

def children (u : Outside d) := (univ : Finset (V d)).filter
  (fun v => ∃ i : Fin d, v = tail i ∧ prev i = u)

theorem child_depth {u : Outside d} {v : V d} (h : v ∈ children u) :
    height v = height (.inr u) + 1 := by
  obtain ⟨i,rfl,rfl⟩ := (mem_filter.mp h).2
  rw [prev_height]; rfl

theorem outside_degree (u : Outside d) :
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

theorem outside_small (u : Outside d) : deg (tree d a) (.inr u) ≤ 2 := by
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
abbrev tip (l : Label d) : V d := l.1

theorem count (v : V d) : (univ.filter (fun l : Label d => tip l = v)).card =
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

theorem binary (pair : Paired a) : (tree d a).Binary tip := by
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

theorem tip_out (l : Label d) : ∃ u, tip l = Sum.inr u := by
  rcases l with ⟨o|u,h⟩
  · have b : 0 < 3 - deg (tree d old) (.inl o) := Nat.zero_lt_of_lt h.isLt
    cases o with
    | none => rw [hub_deg] at b; omega
    | some j => rw [joint_deg old_paired] at b; omega
  exact ⟨u,rfl⟩

theorem port_label (p : Port) : ∃ l : Label d, tip l = port p := by
  have small := outside_small (a:=old) (Sum.inl p : Outside d)
  exact ⟨⟨port p,⟨0,by unfold port; omega⟩⟩,rfl⟩

end
end SempleSteel.Snow

/-! ## 3. Two incident edges cannot have the same mark -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section


variable {W X S C : Type} {T : Core W} {t : X → W} {χ : X → C → S}

/-- Deleting a point with at most one neighbour in a connected
region leaves the rest connected. -/
theorem prune {P : W → Prop} {x w : W} (cv : T.Convex P)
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


def Mark (T : Core W) (t : X → W) (χ : X → C → S) (i : C) (x y : W) :=
  ∃ s u, Hull T t χ i s x ∧ Hull T t χ i u y ∧ s ≠ u

variable {i : C} {x y z w : W}

theorem Mark.symm (m : Mark T t χ i x y) : Mark T t χ i y x := by
  obtain ⟨s,u,p,q,e⟩ := m
  exact ⟨u,s,q,p,e.symm⟩

theorem Mark.blocks (m : Mark T t χ i x y) (ok : DisjointHulls T t χ) {s : S}
    (p : Hull T t χ i s x) (q : Hull T t χ i s y) : False := by
  obtain ⟨a,b,l,r,e⟩ := m
  exact e ((ok _ _ _ _ l p).trans (ok _ _ _ _ q r))

theorem exclusive (ok : DisjointHulls T t χ)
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

theorem marked [Fintype X] [Fintype W] (bin : T.Binary t) (defn : Defines T t χ)
    (ne : x ≠ T.root) : ∃ i, Mark T t χ i x (T.up x) := by
  let R : Regions T C S := ⟨Hull T t χ,hull_convex T t χ,(display_iff T t χ).mp defn.1⟩
  obtain ⟨i,a,b,u,v,h⟩ := necessary χ R bin defn
    (fun l _ rep _ _ inc => inc l rfl rep) x ne
  exact ⟨i,_,_,u,v,h⟩

end
end SempleSteel.Snow

/-! ## 4. Three characters force a local edge colouring -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {S : Type} {χ : Label d → I → S}

theorem trio : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c → ∀ x : I, x = a ∨ x = b ∨ x = c := by
  decide

theorem third : ∀ a b : I, ∃ c : I, a ≠ c ∧ b ≠ c := by decide

theorem central {i j k : I} (ok : DisjointHulls (tree d old) tip χ)
    (m : Mark (tree d old) tip χ i (joint j) hub)
    (n : Mark (tree d old) tip χ i (joint k) hub) : j = k := by
  by_contra ne
  obtain ⟨c,u,v⟩ := third j k
  apply exclusive (w := joint c) ok _ _ m.symm n.symm
  · intro l; obtain ⟨x,e⟩ := tip_out l; simp [e,hub]
  intro z adj
  obtain ⟨x,rfl⟩ := (hub_iff _).mp adj
  rcases trio j k c ne u v x with rfl|rfl|rfl <;> simp

theorem around (j : I) (b : Bool) (v : V d) (adj : (tree d old).Adj (joint j) v) :
    v = hub ∨ v = port (j,b) ∨ v = port (j,!b) := by
  rcases (joint_iff _ _).mp adj with e | ⟨⟨i,c⟩,rfl,h⟩
  · exact .inl e
  change i = j at h
  subst i; cases c <;> cases b <;> simp

structure Paint (χ : Label d → I → S) where
  f : I ≃ I
  g : Port → I
  stem : ∀ j, Mark (tree d old) tip χ (f j) (joint j) hub
  edge : ∀ p, Mark (tree d old) tip χ (g p) (port p) (joint p.1)
  diff : ∀ p, g p ≠ f p.1
  fork : ∀ j, g (j,false) ≠ g (j,true)

theorem paint (defn : Defines (tree d old) tip χ) : Nonempty (Paint χ) := by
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

theorem Paint.shared (P : Paint χ) (ok : DisjointHulls (tree d old) tip χ)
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

/-! ## 5. A different matching of the six outer branches -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {S : Type} {χ : Label d → I → S}

def Cross (a : Port → I) := (∀ p, p.1 ≠ a p) ∧ ∀ i, a (i,false) ≠ a (i,true)

theorem twist (P : Paint χ) :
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

variable {a : Port → I}

theorem Cross.paired (h : Cross a) : Paired a := by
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

theorem port_neighbour {w : V d} {p : Port} (adj : (tree d a).Adj w (port p)) :
    w = joint (a p) ∨ ∃ i, w = tail i ∧ prev i = Sum.inl p := by
  rcases adj with ⟨_,h⟩|⟨_,h⟩
  · right
    rcases w with (o|(_|i)) <;> simp [tree,port,hub,joint] at h
    exact ⟨i,rfl,h⟩
  exact .inl h.symm

theorem changed (h : Cross a) : ¬ SameTree (tree d old) (tree d a) tip tip := by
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

/-! ## 6. Transferring each state to the second tree -/

namespace SempleSteel.Snow
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {S : Type} {χ : Label d → I → S}
variable {a : Port → I}

/-- Pull back a single character. For the colour of stem k, the old
hub state now occupies joint k. The old joint k state takes the
new hub and both other joints. Nothing changes outside the centre. -/
def back (k : I) : V d → V d
  | .inl none => joint k
  | .inl (some j) => if j = k then hub else joint k
  | .inr u => .inr u

theorem from_out (k : I) {u : Outside d} {y : V d} (ne : Sum.inr u ≠ y)
    (le : height y ≤ height (.inr u)) :
    Sum.inr u ≠ back k y ∧ height (back k y) ≤ height (.inr u) := by
  rcases y with (o|v)
  · cases o <;> cases u <;> simp [back,joint,hub,height] <;> split <;>
      simp
  exact ⟨ne,le⟩

theorem restore (P : Paint χ) (ok : DisjointHulls (tree d old) tip χ)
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

theorem impossible (χ : Label d → I → S) : ¬ Defines (tree d old) tip χ := by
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

#print axioms obstruction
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

#print axioms sharp_threshold
#print axioms threshold_iff
end SempleSteel
