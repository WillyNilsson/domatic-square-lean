/-
Two networks, arbitrarily many colors
Lean 4.33.1 (this repository's pinned toolchain), standard library only. Run  lean Square.lean
Ported from the Lean 4.12.0 original (Square.original-lean-4.12.0.txt): List.bind became
List.flatMap and List.mem_cons_self takes implicit arguments. No statement was changed.

The final theorem quantifies over n. For each n, a finite simple undirected
graph with no isolated vertices has no total two-coloring, no closed
four-coloring, and a total (n+1)-coloring of its Cartesian square.

All types and graph notions used here are defined below. The final commands
report the dependencies of the proofs.
-/
import Std

namespace SquareExample

def Listed (A : Type) : Prop := ∃ xs : List A, ∀ a : A, a ∈ xs

def Total {V C : Type} (edge : V → V → Prop) (paint : V → C) : Prop :=
  ∀ v c, ∃ w, edge v w ∧ paint w = c

def Closed {V C : Type} (edge : V → V → Prop) (paint : V → C) : Prop :=
  ∀ v c, ∃ w, (w = v ∨ edge v w) ∧ paint w = c

def Cart {V : Type} (edge : V → V → Prop) (v w : V × V) : Prop :=
  (edge v.1 w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ edge v.2 w.2)

-- A closed four-coloring would put both first bits in every OPEN
-- neighborhood. Request a second bit different from the vertex's own.
theorem merge {V : Type} {edge : V → V → Prop} {p : V → Bool × Bool}
    (h : Closed edge p) : Total edge (fun v => (p v).1) := by
  intro v c
  obtain ⟨w, hw, hp⟩ := h v (c, !(p v).2)
  refine ⟨w, ?_, congrArg Prod.fst hp⟩
  rcases hw with (he|he)
  · subst w
    have hu : (p v).2 = !(p v).2 := congrArg Prod.snd hp
    cases hx : (p v).2 <;> simp [hx] at hu
  · exact he

-- The palette has n+1 colors. Addition is cyclic.
abbrev Col (n : Nat) := Fin (n+1)

def mix {n : Nat} (a b : Col n) : Col n :=
  if h : a.val + b.val < n+1 then ⟨a.val + b.val, h⟩
  else ⟨a.val + b.val - (n+1), by omega⟩

theorem flipMix {n : Nat} (a b : Col n) : mix a b = mix b a := by
  apply Fin.ext
  unfold mix
  split <;> split <;> simp only <;> omega

theorem hit {n : Nat} (a c : Col n) : ∃ b, mix a b = c := by
  by_cases h : a.val ≤ c.val
  · let b : Col n := ⟨c.val - a.val, by omega⟩
    have hb : b.val = c.val - a.val := rfl
    refine ⟨b, ?_⟩
    apply Fin.ext
    unfold mix
    split <;> simp only <;> omega
  · let b : Col n := ⟨c.val + (n+1) - a.val, by omega⟩
    have hb : b.val = c.val + (n+1) - a.val := rfl
    refine ⟨b, ?_⟩
    apply Fin.ext
    unfold mix
    split <;> simp only <;> omega

-- A false test visits one cell per row, a true test one cell per column.
inductive Node (n : Nat) where
  | cell : Col n → Col n → Node n
  | test : Bool → (Col n → Col n) → Col n → Node n

open Node

variable {n : Nat}

def sits (b : Bool) (f : Col n → Col n) (x y : Col n) : Prop :=
  if b then x = f y else y = f x

def Adj : Node n → Node n → Prop
  | cell x y, test b f _ => sits b f x y
  | test b f _, cell x y => sits b f x y
  | _, _ => False

theorem symmetric (v w : Node n) : Adj v w ↔ Adj w v := by
  cases v <;> cases w <;> rfl

theorem loopless (v : Node n) : ¬ Adj v v := by
  cases v <;> simp [Adj]

theorem hasNeighbor (v : Node n) : ∃ w, Adj v w := by
  cases v with
  | cell x y => exact ⟨test false (fun _ => y) 0, rfl⟩
  | test b f t =>
    cases b
    · exact ⟨cell 0 (f 0), rfl⟩
    · exact ⟨cell (f 0) 0, rfl⟩

-- Either a row is all false or we can choose a true cell from every row.
-- Once we have that false row, it is itself a column test.
theorem noTwo (p : Node n → Bool) : ¬ Total Adj p := by
  intro h
  by_cases hr : ∃ x, ∀ y, p (cell x y) = false
  · obtain ⟨x,hx⟩ := hr
    obtain ⟨w,adj,col⟩ := h (test true (fun _ => x) 0) true
    cases w with
    | test b f t => exact False.elim adj
    | cell u v =>
      change u = x at adj
      subst u
      rw [hx] at col
      contradiction
  · have pick : ∀ x, ∃ y, p (cell x y) = true := by
      intro x
      by_cases hw : ∃ y, p (cell x y) = true
      · exact hw
      · apply False.elim
        apply hr
        refine ⟨x, fun y => ?_⟩
        cases hh : p (cell x y) with
        | false => rfl
        | true => exact False.elim (hw ⟨y,hh⟩)
    let f := fun x => Classical.choose (pick x)
    have hf : ∀ x, p (cell x (f x)) = true := fun x => Classical.choose_spec (pick x)
    obtain ⟨w,adj,col⟩ := h (test false f 0) false
    cases w with
    | test b g t => exact False.elim adj
    | cell u v =>
      change v = f u at adj
      subst v
      rw [hf] at col
      contradiction

theorem noFour (p : Node n → Bool × Bool) : ¬ Closed Adj p :=
  fun h => noTwo _ (merge h)

-- The two mixed cases make opposite guesses about the test type.
def paint : Node n × Node n → Col n
  | (cell _ _, cell _ _) => 0
  | (test b _ a, cell x y) => mix a (if b then y else x)
  | (cell x y, test b _ a) => mix a (if b then x else y)
  | (test _ _ a, test _ _ b) => mix a b

theorem squareTotal (n : Nat) : Total (@Cart _ (@Adj n)) (@paint n) := by
  rintro ⟨v,w⟩ c
  cases v with
  | cell x y =>
    cases w with
    | cell u z =>
      obtain ⟨a,ha⟩ := hit u c
      refine ⟨(test false (fun _ => y) a, cell u z), Or.inl ⟨rfl,rfl⟩, ?_⟩
      exact (flipMix a u).trans ha
    | test b g t =>
      obtain ⟨a,ha⟩ := hit t c
      refine ⟨(test false (fun _ => y) a, test b g t), Or.inl ⟨rfl,rfl⟩, ?_⟩
      exact (flipMix a t).trans ha
  | test b f s =>
    cases w with
    | cell u z =>
      obtain ⟨a,ha⟩ := hit s c
      exact ⟨(test b f s, test false (fun _ => z) a), Or.inr ⟨rfl,rfl⟩, ha⟩
    | test d g t =>
      obtain ⟨a,ha⟩ := hit s c
      obtain ⟨e,he⟩ := hit t c
      cases b <;> cases d
      · exact ⟨(test false f s, cell a (g a)), Or.inr ⟨rfl,rfl⟩, ha⟩
      · exact ⟨(cell e (f e), test true g t), Or.inl ⟨rfl,rfl⟩, he⟩
      · exact ⟨(cell (f e) e, test false g t), Or.inl ⟨rfl,rfl⟩, he⟩
      · exact ⟨(test true f s, cell (g a) a), Or.inr ⟨rfl,rfl⟩, ha⟩

-- Finiteness is proved by complete finite lists, including function spaces.
theorem listFin (m : Nat) : Listed (Fin m) := by
  induction m with
  | zero => exact ⟨[], fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨xs,hxs⟩ := ih
    refine ⟨0 :: xs.map Fin.succ, ?_⟩
    intro x
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self
    | succ i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,hxs i,rfl⟩))

theorem listMaps {A B : Type} [DecidableEq A] (a : Listed A) (b : Listed B)
    (b₀ : B) : Listed (A → B) := by
  obtain ⟨xs,hx⟩ := a
  obtain ⟨ys,hy⟩ := b
  have partialList (l : List A) : ∃ gs : List (A → B), ∀ f : A → B,
      ∃ g ∈ gs, ∀ i ∈ l, g i = f i := by
    induction l with
    | nil =>
      exact ⟨[fun _ => b₀],fun _ => ⟨_,List.mem_cons_self, by simp⟩⟩
    | cons x tail ih =>
      obtain ⟨gs,hg⟩ := ih
      let put := fun (g : A → B) (v : B) (i : A) => if i = x then v else g i
      refine ⟨gs.flatMap (fun g => ys.map (put g)), ?_⟩
      intro f
      obtain ⟨g,hg,hmatch⟩ := hg f
      refine ⟨put g (f x),List.mem_flatMap.mpr
        ⟨g,hg,List.mem_map.mpr ⟨f x,hy _,rfl⟩⟩, ?_⟩
      intro i hi
      by_cases he : i = x
      · simp [put,he]
      · have ht := (List.mem_cons.mp hi).resolve_left he
        simp [put,he,hmatch i ht]
  obtain ⟨gs,hg⟩ := partialList xs
  refine ⟨gs, ?_⟩
  intro f
  obtain ⟨g,hm,he⟩ := hg f
  have eq : g = f := funext (fun x => he x (hx x))
  exact eq ▸ hm

theorem finiteNodes (n : Nat) : Listed (Node n) := by
  have col : Listed (Col n) := listFin _
  obtain ⟨fs,hf⟩ := listMaps col col (0 : Col n)
  obtain ⟨cs,hc⟩ := col
  let cells := cs.flatMap (fun x => cs.map (cell x))
  let tests := [false,true].flatMap (fun b => fs.flatMap (fun f => cs.map (test b f)))
  refine ⟨cells ++ tests, ?_⟩
  intro v
  apply List.mem_append.mpr
  cases v with
  | cell x y =>
    exact Or.inl (List.mem_flatMap.mpr ⟨x,hc _,List.mem_map.mpr ⟨y,hc _,rfl⟩⟩)
  | test b f a =>
    have hb : b ∈ [false,true] := by cases b <;> simp
    exact Or.inr (List.mem_flatMap.mpr
      ⟨b,hb,List.mem_flatMap.mpr ⟨f,hf _,List.mem_map.mpr ⟨a,hc _,rfl⟩⟩⟩)

theorem unboundedSquare (n : Nat) :
    ∃ (V : Type) (edge : V → V → Prop),
      Listed V ∧ Nonempty V ∧
      (∀ v w, edge v w ↔ edge w v) ∧ (∀ v, ¬edge v v) ∧
      (∀ v, ∃ w, edge v w) ∧
      (∀ p : V → Bool, ¬Total edge p) ∧
      (∀ p : V → Bool × Bool, ¬Closed edge p) ∧
      (∃ p : V × V → Fin (n+1), Total (Cart edge) p ∧ Closed (Cart edge) p) := by
  refine ⟨Node n, @Adj n, finiteNodes n, ⟨cell 0 0⟩, symmetric, loopless, hasNeighbor,
    noTwo, noFour, paint, squareTotal n, ?_⟩
  intro v c
  obtain ⟨w,hw,hcol⟩ := squareTotal n v c
  exact ⟨w, Or.inr hw, hcol⟩

#print axioms SquareExample.unboundedSquare
end SquareExample
