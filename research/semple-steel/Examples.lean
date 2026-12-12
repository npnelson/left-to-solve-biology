import Construction

/-! Examples for the verified construction. The runtime checks are separate
from the proof of the unrestricted threshold. -/
namespace SempleSteel.Smoke
open SempleSteel SempleSteel.Build

/-- An internal snowflake. Hub 0, joints 1–3, six ports 4–9, and a
one-edge extension at port 4. -/
def exampleTree : Core (Fin 11) where
  root := 0
  up v := [0,0,0,0,1,1,2,2,3,3,4].get v
  depth v := v.val
  fixed := by decide
  decreases := by decide

def exampleTips : Fin 13 → Fin 11 := [4,5,5,6,6,7,7,8,8,9,9,10,10].get
def exampleHint : Fin 11 → Fin 4 := [0,1,0,3,3,2,1,3,2,0,0].get

open Finset
def degreeTest (v : Fin 11) :=
  (univ.filter (fun x => exampleTips x = v)).card +
    (univ.filter (fun y => (v ≠ exampleTree.root ∧ exampleTree.up v = y) ∨
      (y ≠ exampleTree.root ∧ exampleTree.up y = v))).card

theorem example_binary : exampleTree.Binary exampleTips := by
  have h : ∀ v, degreeTest v = 3 := by decide +kernel
  intro v
  refine Eq.trans ?_ (h v)
  unfold Core.degree degreeTest
  refine congrArg₂ Nat.add (congrArg Finset.card ?_) (congrArg Finset.card ?_)
  · ext l; simp
  ext u; simp [Core.Adj]

-- The first two evaluations return true and false respectively.
#eval check exampleTree exampleTips exampleHint 4
#eval check exampleTree exampleTips (fun _ => (0 : Fin 4)) 4
#eval (generate exampleTree exampleTips 4 4 (some exampleHint)).map fun χ =>
  (List.finRange 4).map fun i => (List.finRange 13).map fun l => (χ l i).val


def path (m : ℕ) : Core (Fin (m+1)) where
  root := 0
  up i := ⟨i.val - 1,by omega⟩
  depth i := i.val
  fixed := rfl
  decreases i h := by
    have : i.val ≠ 0 := by intro e; exact h (Fin.ext e)
    change i.val - 1 < i.val
    omega

def tips (m : ℕ) (l : Fin (m+3)) : Fin (m+1) :=
  ⟨min m (l.val - 1),by omega⟩

/-- Check a periodic colouring and a constant one, then count the states. -/
def runExample (m r k : ℕ) (h : 0 < k) : Bool × Bool × List ℕ :=
  let f := fun i : Fin (m+1) => (⟨i.val % k,Nat.mod_lt _ h⟩ : Fin k)
  let a := check (path m) (tips m) f r
  let b := check (path m) (tips m) (fun _ => (⟨0,h⟩ : Fin k)) r
  let counts := if a then match generate (path m) (tips m) r k (some f) with
    | none => []
    | some χ => (List.finRange k).map fun i =>
      ((List.finRange (m+3)).map fun l => χ l i).eraseDups.length
    else []
  (a,b,counts)

#eval runExample 10 4 4 (by decide)
#eval runExample 13 4 5 (by decide)
#eval runExample 16 4 6 (by decide)
-- Search without a hint, with a rejected hint, and with insufficient capacity.
#eval (generate (path 3) (tips 3) 2 4).isSome
#eval (generate (path 3) (tips 3) 2 4 (some (fun _ => 0))).isSome
#eval (generate (path 3) (tips 3) 2 2).isSome

end SempleSteel.Smoke
