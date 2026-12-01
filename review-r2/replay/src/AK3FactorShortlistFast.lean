import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness

abbrev fastMul := codeOps.mul
abbrev fastInv := codeOps.inv

def fastConj (x y : Code) := fastMul (fastMul x y) (fastInv x)

def fastPower (x : Code) (n : Nat) : Code :=
  n.rec (code 0) (fun _ v => fastMul v x)

def fastValue (w : List Int) (n : Nat) (state : Array Code) :
    Gate → Code
  | (k,i,j,t) =>
    let get := fun x => state[x]?.getD (code 0)
    if k = 0 then fastMul (get i) (get j)
    else if k = 1 then fastInv (get i)
    else if k = 2 then
      fastConj (readW codeOps (fun z => if z.val = 0 then code i else if z.val = 5 then code j else code 0) w) (code t)
    else if k = 3 then fastConj (fastPower (code i) n) (code j)
    else code i

def fastEval (w : List Int) (n : Nat) : Array Code → List Gate → Array Code
  | s, [] => s
  | s, g::gs => fastEval w n (s.push (fastValue w n s g)) gs

def fastPairs (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) :=
  let s := fastEval w n #[] gs
  rs.map fun (i,j) => (s[i]?.getD (code 0),s[j]?.getD (code 0))

def fastStep (ps : List (Code × Code)) (x : Code) : Array Code → Code × Array Code :=
  match ps with
  | [] => fun s => (x,s)
  | (l,r)::xs => fun s => fastStep xs (fastMul (fastMul (fastInv l) x) (fastInv r)) (s.push x)

def fastTest (w : List Int) (n : Nat) (gs : List Gate) (rs : List Root) (ls : List Link) : Bool :=
  let ps := fastPairs w n gs rs
  let l := ps.foldl (fun a p => fastMul a p.1) (code 0)
  let r := ps.foldl (fun a p => fastMul p.2 a) (code 0)
  let rinv := fastInv r
  (List.range 60).any (fun k => fastConj (code k) l == rinv) &&
    (List.range 60).any (fun k =>
      let x := code k
      let (v,s) := fastStep ps x #[]
      v == x && ls.all (fun (i,j,a) =>
        (s[j]?.getD (code 0)).val == slot a (s[i]?.getD (code 0)).val))

def fastResidues (w : List Int) : List Nat :=
  (List.range 2).flatMap fun p =>
    if fastTest w p gates0 roots0 links0 then
      ([p,p+2,p+4]).flatMap fun q =>
        if fastTest w q gates1 roots1 links1 then
          ([q,q+6,q+12,q+18,q+24]).filter fun r =>
            fastTest w r gates2 roots2 links2 && fastTest w r gates3 roots3 links3 &&
              fastTest w r gates4 roots4 links4
        else []
    else []

def fastWord (w : List Int) : Bool := fastResidues w == expected w

end AK3.FactorLower.Shortlist
