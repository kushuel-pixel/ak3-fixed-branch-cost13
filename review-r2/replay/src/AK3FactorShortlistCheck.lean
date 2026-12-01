import AK3FactorLowerPlanSix
import AK3FactorShortlistData

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

abbrev Gate := Nat × Nat × Nat × Nat
abbrev Root := Nat × Nat
abbrev Link := Nat × Nat × Nat

def readPairs (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) : List (Code × Code) :=
  let s := runPlan w n 0 0 gs
  rs.map fun (i,j) => (code (slot s i), code (slot s j))

def trace (ps : List (Code × Code)) (v : Code) (i s : Nat) : Code × Nat :=
  match ps with
  | [] => (v,s)
  | (l,r)::xs =>
    trace xs (packedOps.mul (packedOps.mul (packedOps.inv l) v) (packedOps.inv r))
      (i+1) (addSlot s i v.val)

def checkStart (ps : List (Code × Code)) (ls : List Link) (x : Code) : Bool :=
  let (v,s) := trace ps x 0 0
  v == x && ls.all (fun (i,j,a) => slot s j == slot a (slot s i))

def testPairs (ps : List (Code × Code)) (ls : List Link) : Bool :=
  let (l,r) := products ps
  let rinv := packedOps.inv r
  (List.range 60).any (fun k => conjugateCode (code k) l == rinv) &&
    (List.range 60).any (fun k => checkStart ps ls (code k))

def test (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) (ls : List Link) : Bool :=
  testPairs (readPairs w n gs rs) ls

def first (w : List Int) (r : Nat) := test w (r%2) gates0 roots0 links0
def second (w : List Int) (r : Nat) := test w (r%6) gates1 roots1 links1
def third (w : List Int) (r : Nat) := test w r gates2 roots2 links2
def fourth (w : List Int) (r : Nat) := test w r gates3 roots3 links3
def fifth (w : List Int) (r : Nat) := test w r gates4 roots4 links4

def lastThree (w : List Int) (r : Nat) := third w r && fourth w r && fifth w r

def alphabet : List Int := [-1,1,-6,6]

/-- Visit the whole prefix tree of freely reduced words, including internal nodes. -/
def allWords (P : List Int → Bool) (w : List Int) : Nat → Bool
  | 0 => P w
  | n+1 => P w && alphabet.all fun a =>
    if w.head? == some (-a) then true else allWords P (a::w) n

def allSuffixes (P : List Int → Bool) (w : List Int) : Nat → Nat → Bool
  | 0, tail => allWords P w tail
  | d+1, tail => P w && alphabet.all fun a =>
    if w.head? == some (-a) then true else allSuffixes P (a::w) d tail

def residuesWith (F S T : Nat → Bool) : List Nat :=
  (List.range 2).flatMap fun p =>
    if F p then
      ([p,p+2,p+4]).flatMap fun q =>
        if S q then
          ([q,q+6,q+12,q+18,q+24]).filter T
        else []
    else []

def residues (w : List Int) : List Nat :=
  residuesWith (fun p => test w p gates0 roots0 links0)
    (fun q => test w q gates1 roots1 links1) (lastThree w)

def expected (w : List Int) : List Nat :=
  if w = survivingSkeleton then [4] else []

def checkWord (w : List Int) : Bool := residues w == expected w

example : residues survivingSkeleton = [4] := by decide +kernel

end AK3.FactorLower.Shortlist
