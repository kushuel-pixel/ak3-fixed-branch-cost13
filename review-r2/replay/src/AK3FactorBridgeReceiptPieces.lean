import AK3FactorBridgeReceiptCheck

namespace AK3.FactorBridge
set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def coreValue (r : Route) (a b p : Nat) : Nat × Nat :=
  let e := r.edge
  let B := idMul (idMul (idMul e b) (idInv e)) (idInv a)
  let c := if r.cross = 8 then 0 else idMul (idInv B) (idMul (idMul e p) (mid r).1)
  (c,idMul (idMul (idInv c) (idInv B)) (idQ r.here))

def takeCoreLeft (r : Route) (p nb : Nat) : Trial Nat :=
  if r.cross=8 then pure 0 else do
    let u ← takeMul r.edge p
    let z ← takeMul u (mid r).1
    takeMul nb z

def takeCore (r : Route) (a b p : Nat) : Trial (Nat × Nat) := do
  let nr ← takeInv r.edge
  let na ← takeInv a
  let x ← takeMul r.edge b
  let y ← takeMul x nr
  let B ← takeMul y na
  let nb ← takeInv B
  let c ← takeCoreLeft r p nb
  let nc ← takeInv c
  let cr ← takeMul nc nb
  let Q ← takeQ r.here
  let out ← takeMul cr Q
  pure (c,out)

theorem follow_core (rev : ReverseAll) (r : Route) (a b p : Nat) :
    Follows (takeCore r a b p) (coreValue r a b p) := by
  have left (g : Nat) :
      Follows (takeCoreLeft r p g)
        (if r.cross=8 then 0 else idMul g (idMul (idMul r.edge p) (mid r).1)) := by
    unfold takeCoreLeft
    split_ifs
    · exact follow_pure 0
    · apply follow_bind (follow_mul rev r.edge p)
      apply follow_bind (follow_mul rev _ (mid r).1)
      apply follow_mul rev
  unfold takeCore coreValue
  apply follow_bind (follow_inv rev r.edge)
  apply follow_bind (follow_inv rev a)
  apply follow_bind (follow_mul rev r.edge b)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_inv rev _)
  apply follow_bind (left _)
  apply follow_bind (follow_inv rev _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_bind (follow_q rev _)
  apply follow_bind (follow_mul rev _ _)
  apply follow_pure

structure PropProduct where
  first : Nat
  last : Nat
  partA : List Nat
  partB : List Nat

structure RowPieces where
  left : PropProduct
  right : PropProduct
  prefixResult : Nat
  prefixReceipt : List Nat
  coreReceipt : List Nat

def testA (xs : List Term) (p : PropProduct) : Bool :=
  takeProduct lowIds (xs.take 4) 0 p.partA == some (p.first,[])

def testB (xs : List Term) (p : PropProduct) : Bool :=
  takeProduct lowIds (xs.drop 4) p.first p.partB == some (p.last,[])

theorem piece_product (rev : ReverseAll) (xs : List Term) (p : PropProduct)
    (h0 : testA xs p = true) (h1 : testB xs p = true) :
    idProduct lowIds xs = p.last := by
  have q0 := follow_product rev lowIds (xs.take 4) 0 p.first p.partA [] (beq_iff_eq.mp h0)
  have q1 := follow_product rev lowIds (xs.drop 4) p.first p.last p.partB [] (beq_iff_eq.mp h1)
  unfold idProduct
  conv => lhs; rw [← List.take_append_drop 4 xs]
  rw [List.foldl_append,← q0,← q1]

def testPre (r : Route) (p : RowPieces) : Bool :=
  takeProduct lowIds (pre r) 0 p.prefixReceipt == some (p.prefixResult,[])

def testCoreAt (k j : Nat) (p : RowPieces) : Bool :=
  takeCore (routeAt k j) p.left.last p.right.last p.prefixResult p.coreReceipt ==
    some (archivedAt k j,[])

theorem all_pieces_sound (rev : ReverseAll) (k j : Nat) (p : RowPieces)
    (a : testA (routeAt k j).left p.left = true) (b : testB (routeAt k j).left p.left = true)
    (c : testA (routeAt k j).right p.right = true) (d : testB (routeAt k j).right p.right = true)
    (e : testPre (routeAt k j) p = true) (f : testCoreAt k j p = true) :
    idRow lowIds (routeAt k j) = archivedAt k j := by
  have la := piece_product rev (routeAt k j).left p.left a b
  have ra := piece_product rev (routeAt k j).right p.right c d
  have pr := follow_product rev lowIds (pre (routeAt k j)) 0 p.prefixResult p.prefixReceipt [] (beq_iff_eq.mp e)
  have fc := follow_core rev (routeAt k j) p.left.last p.right.last p.prefixResult
    (archivedAt k j) p.coreReceipt [] (beq_iff_eq.mp f)
  unfold idRow
  dsimp only
  rw [la,ra,show idProduct lowIds (pre (routeAt k j)) = p.prefixResult from pr.symm]
  exact fc.symm

#print axioms all_pieces_sound
end AK3.FactorBridge
