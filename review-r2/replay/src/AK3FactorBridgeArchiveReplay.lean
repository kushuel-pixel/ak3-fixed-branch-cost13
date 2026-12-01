import AK3FactorBridgeArchiveCheck

namespace AK3.FactorBridge
set_option maxRecDepth 28000
set_option maxHeartbeats 450000

theorem flat_test_eq (k i : Nat) (hk : k < 6) : testOld k i = flatTest k i := by
  unfold testOld flatTest
  rw [flat_archive_eq k hk]

private theorem gate_prefix (a b : Array Nat) (n : Nat) (g : Gate4)
    (h : ∀ j < n, a[j]?.getD badId = b[j]?.getD badId)
    (hg : gatePrecedes n g) : oldIdValue a g = oldIdValue b g := by
  rcases g with ⟨k,u,v,w⟩
  simp only [gatePrecedes,oldIdValue] at hg ⊢
  by_cases h0 : k = 0
  · simp only [h0,ite_true] at hg ⊢
    rw [h u hg.1,h v hg.2]
  · by_cases h1 : k = 1
    · simp only [h1,show ¬ (1:Nat) = 0 by decide,ite_true,ite_false] at hg ⊢
      rw [h u hg]
    · simp only [h0,h1,ite_false]

private theorem archiveFold (gs : List Gate4) (v a : Array Nat) (n : Nat)
    (ha : a.size = n) (same : ∀ i < n, a[i]?.getD badId = v[i]?.getD badId)
    (steps : ∀ i g, gs[i]? = some g → savedGate v (n+i) g) :
    ∀ i < n+gs.length,
      (gs.foldl (fun ar g => ar.push (oldIdValue ar g)) a)[i]?.getD badId =
        v[i]?.getD badId := by
  induction gs generalizing a n with
  | nil => simpa only [List.length_nil,Nat.add_zero,List.foldl_nil] using same
  | cons g gs ih =>
    have hs : savedGate v n g := by simpa only [Nat.add_zero] using steps 0 g rfl
    let val := oldIdValue a g
    have eq : val = v[n]?.getD badId := (gate_prefix a v n g same hs.1).trans hs.2.symm
    have news : ∀ j < n+1, (a.push val)[j]?.getD badId = v[j]?.getD badId := by
      intro j hj
      rw [Array.getElem?_push,ha]
      by_cases he : j = n
      · subst j
        simp only [ite_true,Option.getD_some]
        exact eq
      · have hlt : j < n := by omega
        simpa only [he,ite_false,hlt,ite_true] using same j hlt
    have follow : ∀ i t, gs[i]? = some t → savedGate v (n+1+i) t := by
      intro i t ht
      have hb := steps (i+1) t ht
      rw [show n+1+i = n+(i+1) by omega]
      exact hb
    have hh := ih (a.push val) (n+1) (by simp [ha]) news follow
    intro i hi
    exact hh i (by simp only [List.length_cons] at hi; omega)

def archiveBound (k : Nat) : Bool :=
  (oldCode k).2.1.all fun (i,j) => decide (i < (oldCode k).1.length ∧ j < (oldCode k).1.length)

private theorem generic_replay (rev : ReverseAll) (gs : List Gate4) (rs : List (Nat × Nat))
    (vs : Array Nat)
    (bound : rs.all (fun (i,j) => decide (i < gs.length ∧ j < gs.length)) = true)
    (checked : ∀ i < gs.length, gateTest gs vs i = true) :
    oldIdTerms gs rs = rs.map (fun (a,b) => (vs[a]?.getD badId,vs[b]?.getD badId)) := by
  have ts : ∀ i g, gs[i]? = some g → savedGate vs (0+i) g := by
    intro i g hi
    have hh : i < gs.length := by
      by_contra H
      have he : gs[i]? = none := List.getElem?_eq_none (by omega)
      rw [he] at hi
      cases hi
    simpa only [Nat.zero_add] using gateTest_sound rev gs vs i g hi (checked i hh)
  have main := archiveFold gs vs (#[] : Array Nat) 0 rfl (by intro _ h; omega) ts
  have roots (p : Nat × Nat) (h : p ∈ rs) : p.1 < gs.length ∧ p.2 < gs.length :=
    of_decide_eq_true (List.all_eq_true.mp bound p h)
  unfold oldIdTerms
  dsimp only
  apply List.map_congr_left
  intro p h
  rcases p with ⟨a,b⟩
  have ha := roots (a,b) h
  simp only [Nat.zero_add] at main
  exact Prod.ext (main a ha.1) (main b ha.2)

theorem old_terms_replay (rev : ReverseAll) (k : Nat) (bound : archiveBound k = true)
    (checked : ∀ i < (oldCode k).1.length, testOld k i = true) :
    oldIdTerms (oldCode k).1 (oldCode k).2.1 = archivedRoots k :=
  generic_replay rev (oldCode k).1 (oldCode k).2.1 (oldCode k).2.2 bound checked

#print axioms old_terms_replay
end AK3.FactorBridge
