import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# βη-normalization by interaction nets

Source: https://mathoverflow.net/questions/126941 (Anton Salikhmetov).
Credit: @samuelkahessay

The parenthetical specification is the observable one. On **every** untyped
term, including open terms, the encoded net has a normal form precisely when
the term does, and any output is the encoding of a βη-normal reduct. No
optimal-sharing or time bound is required. We give the affirmative answer
by asking for a concrete family of ordinary interaction nets. The sequential
simulation idea was also discussed in LTS desk note #1682739.

Use de Bruijn indices from zero. The three constructors below are a bijective
coding by natural numbers. The residue mod 3 determines the constructor.
For an application use Nat.unpair on the quotient. Each child code is smaller
than the parent, so every input decodes. A free index is allowed.

The finite positive inference system below defines the standard contextual
one-step relation and the grammar of βη-normal forms. A rule is a pair of its
premise list and its conclusion. Its variables range over all natural numbers.
-/
namespace OMA.S_mo_126941

def varC (i : ℕ) := 3 * i
def lamC (a : ℕ) := 3 * a + 1
def appC (a b : ℕ) := 3 * Nat.pair a b + 2

abbrev Fact := List ℕ
abbrev Rule := List Fact × Fact

/-- Raise free indices at and above cutoff i in a, obtaining b. -/
def up (i a b : ℕ) : Fact := [0, i, a, b]
/-- Substitute u for index i in a, removing the binder, obtaining b. -/
def sub (i u a b : ℕ) : Fact := [1, i, u, a, b]
/-- The variable at index i occurs free in a. -/
def occurs (i a : ℕ) : Fact := [2, i, a]
/-- The abstraction with body a is not an η-redex. -/
def safe (a : ℕ) : Fact := [3, a]
def neutral (a : ℕ) : Fact := [4, a]
def normal (a : ℕ) : Fact := [5, a]
def reduct (a b : ℕ) : Fact := [6, a, b]
/-- There is a finite βη reduction to the normal form b (possibly zero steps). -/
def answer (a b : ℕ) : Fact := [7, a, b]

def rules (v : List ℕ) : List Rule :=
  let i := v.getD 0 0
  let j := v.getD 1 0
  let a := v.getD 2 0
  let b := v.getD 3 0
  let c := v.getD 4 0
  let d := v.getD 5 0
  [ -- Shift, including indices strictly below the cutoff.
    ([], up (i+j+1) (varC i) (varC i)),
    ([], up i (varC (i+j)) (varC (i+j+1))),
    ([up (i+1) a b], up i (lamC a) (lamC b)),
    ([up i a c, up i b d], up i (appC a b) (appC c d)),
    -- Capture-avoiding substitution. Raise the replacement under a binder.
    ([], sub (i+j+1) a (varC i) (varC i)),
    ([], sub i a (varC i) a),
    ([], sub i a (varC (i+j+1)) (varC (i+j))),
    ([up 0 a b, sub (i+1) b c d], sub i a (lamC c) (lamC d)),
    ([sub i j a c, sub i j b d], sub i j (appC a b) (appC c d)),
    -- Free occurrence and the complement of the η-redex pattern.
    ([], occurs i (varC i)),
    ([occurs (i+1) a], occurs i (lamC a)),
    ([occurs i a], occurs i (appC a b)),
    ([occurs i b], occurs i (appC a b)),
    ([], safe (varC i)),
    ([], safe (lamC a)),
    ([], safe (appC a (lamC b))),
    ([], safe (appC a (appC b c))),
    ([], safe (appC a (varC (i+1)))),
    ([occurs 0 a], safe (appC a (varC 0))),
    -- β-normal applications have a neutral head. Abstractions must also be η-normal.
    ([], neutral (varC i)),
    ([neutral a, normal b], neutral (appC a b)),
    ([neutral a], normal a),
    ([normal a, safe a], normal (lamC a)),
    -- β, η (the left operand is a shift, so index zero is not free there), contexts.
    ([sub 0 b a c], reduct (appC (lamC a) b) c),
    ([up 0 a b], reduct (lamC (appC b (varC 0))) a),
    ([reduct a b], reduct (lamC a) (lamC b)),
    ([reduct a b], reduct (appC a c) (appC b c)),
    ([reduct a b], reduct (appC c a) (appC c b)),
    ([normal a], answer a a),
    ([reduct a b, answer b c], answer a c) ]

/-- Least collection of judgments closed under all instances of the above rules. -/
def derives (f : Fact) : Prop :=
  ∀ D : Fact → Prop, (∀ v r, r ∈ rules v → (∀ p ∈ r.1, D p) → D r.2) → D f

open Turing.PartrecToTM2

/-
Interaction nets in spine form. The alphabet has the four data letters of
Mathlib's binary stack encoding (unary agents), a nullary end agent, and
a finite set of control agents. K' indexes the four chain roots. Each
control has its principal port on one selected chain, three auxiliary
ports on the other chains, and an auxiliary port to the external root.
The active pair consists of the control and the top letter or end agent.
A rule sees only their two labels. It replaces the letter by a fixed
word connected to the old tail (or recreates the end for an empty chain),
passes through the three other wires, and routes the root to the new
control. On termination it installs an output agent with four auxiliaries
on the chains and its principal port free. Thus no interaction is possible
in an output, and in a running net exactly one pair can interact.
-/
abbrev Chains := K' → List Γ'
abbrev Net (Q : Type) := Option Q × Chains

structure System (Q : Type) where
  start : Q
  port : Q → K'
  rule : Q → Option Γ' → Option Q × List Γ'

/-- A finite signature, using Q only as a supply of names. -/
def finiteSystem {Q : Type} (M : System Q) : Prop :=
  ∃ S : Finset Q, M.start ∈ S ∧
    ∀ q ∈ S, ∀ a q', (M.rule q a).1 = some q' → q' ∈ S

def interact {Q : Type} (M : System Q) : Net Q → Option (Net Q)
  | (none, _) => none
  | (some q, s) =>
    let k := M.port q
    let r := M.rule q (s k).head?
    some (r.1, Function.update s k (r.2 ++ (s k).tail))

/-- Fix the uniform input/output encoding independently of the net's rules. -/
def tape (n : ℕ) : Chains := K'.elim (trList [n]) [] [] []

def result {Q : Type} (M : System Q) (n : ℕ) : Part (Net Q) :=
  StateTransition.eval (interact M) (some M.start, tape n)

theorem main :
    ∃ (Q : Type) (M : System Q), finiteSystem M ∧
      ∀ n : ℕ,
        ((result M n).Dom ↔ ∃ b, derives (answer n b)) ∧
        ∀ z ∈ result M n, ∃ b, derives (answer n b) ∧ z = (none, tape b) := by
  sorry

end OMA.S_mo_126941
