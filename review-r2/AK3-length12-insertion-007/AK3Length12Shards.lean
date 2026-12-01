import AK3Length12Bridge
import AK3FactorDfaCandidates

namespace AK3.FactorLower.Shortlist
open AK3.FactorBridge AK3.FactorWitness
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def allowed12 (z : List Int × Nat) : Bool :=
  z == (rejectedA,10) || z == (rejectedB,4) || z == (lengthTwelveSurvivor,22)

def exactShard12 (b : List Int) (n : Nat) : List (List Int × Nat) :=
  (collectExact12 b (runMachine M0 b) (runMachine M1 b) n).flatMap fun w =>
    ([4,10,16,22,28].filter (acceptsTail12 w)).map (fun r => (w,r))

def shardCheck12 (b : List Int) (n : Nat) : Bool :=
  (exactShard12 b n).all allowed12

theorem raw_allowed12_from_shards (w : List Int) (r : Fin 30)
    (hw : Reduced w) (hlen : w.length = 12) (hp : RawPasses w r)
    (k : Nat) (hk : k ≤ 12)
    (checks : ∀ b ∈ leaves [] k, shardCheck12 b (12-k) = true) :
    allowed12 (w,r.val) = true := by
  have p0 := (first_eq_full w r).trans hp.1
  have p1 := (second_eq_full w r).trans hp.2.1
  obtain ⟨hr,ha⟩ := (two_tests_characterization w hw r.val).mp ⟨p0,p1⟩
  let pre := w.take (12-k)
  let b := w.drop (12-k)
  have eq : pre ++ b = w := List.take_append_drop _ _
  have lev : pre.length = 12-k := by simp [pre,hlen]
  have bl : b.length = k := by simp [b,hlen]; omega
  have strip (u v : List Int) (hu : Reduced (u++v)) : Reduced v := by
    induction u with
    | nil => exact hu
    | cons a u ih => exact ih hu.2.2
  have br : Reduced b := strip pre b (eq ▸ hw)
  have bm : b ∈ leaves [] k := by
    have h := leaves_cover b [] (by simpa using br)
    simpa only [List.append_nil,bl] using h
  have cm := collectExact12_cover pre b (eq ▸ hw) (eq ▸ ha)
  rw [eq,lev] at cm
  have rs : r.val ∈ [4,10,16,22,28] := by
    have hh := r.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have ht : acceptsTail12 w r.val = true := by
    simp only [acceptsTail12,← test_eq, Bool.and_eq_true]
    exact ⟨⟨hp.2.2.1,hp.2.2.2.1⟩,hp.2.2.2.2⟩
  have mem : (w,r.val) ∈ exactShard12 b (12-k) := by
    exact List.mem_flatMap.mpr ⟨w,cm,List.mem_map.mpr ⟨r.val,List.mem_filter.mpr ⟨rs,ht⟩,rfl⟩⟩
  exact List.all_eq_true.mp (checks _ bm) _ mem

#print axioms raw_allowed12_from_shards
end AK3.FactorLower.Shortlist

