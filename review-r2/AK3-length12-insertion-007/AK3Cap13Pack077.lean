import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix311 : List Int := [-6,-6,1,6,1,1]
private def w311_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,-6,1,6,1,1]
private theorem k311_0 : ClosedSkeleton12 w311_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_1 : List Int := [-1,6,-1,-1,-6,-1,-6,-6,1,6,1,1]
private theorem k311_1 : ClosedSkeleton12 w311_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_1 28 (by decide +kernel))
private def w311_2 : List Int := [-6,-1,-6,1,-6,-1,-6,-6,1,6,1,1]
private theorem k311_2 : ClosedSkeleton12 w311_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_3 : List Int := [-1,6,-1,-1,6,-1,-6,-6,1,6,1,1]
private theorem k311_3 : ClosedSkeleton12 w311_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_3 28 (by decide +kernel))
private def w311_4 : List Int := [-6,-1,-6,1,6,-1,-6,-6,1,6,1,1]
private theorem k311_4 : ClosedSkeleton12 w311_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_5 : List Int := [-1,-6,-6,1,1,1,-6,-6,1,6,1,1]
private theorem k311_5 : ClosedSkeleton12 w311_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_5 28 (by decide +kernel))
private def w311_6 : List Int := [1,6,1,1,-6,1,-6,-6,1,6,1,1]
private theorem k311_6 : ClosedSkeleton12 w311_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_6 28 (by decide +kernel))
private def w311_7 : List Int := [6,1,6,1,-6,1,-6,-6,1,6,1,1]
private theorem k311_7 : ClosedSkeleton12 w311_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_7 28 (by decide +kernel))
private def w311_8 : List Int := [-6,1,-6,-1,6,1,-6,-6,1,6,1,1]
private theorem k311_8 : ClosedSkeleton12 w311_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_9 : List Int := [6,1,-6,1,6,1,-6,-6,1,6,1,1]
private theorem k311_9 : ClosedSkeleton12 w311_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w311_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w311_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w311_9 28 (by decide +kernel))
private def w311_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,-6,1,6,1,1]
private theorem k311_10 : ClosedSkeleton12 w311_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w311_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,-6,1,6,1,1]
private theorem k311_11 : ClosedSkeleton12 w311_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket311 : List (List Int) := [w311_0,w311_1,w311_2,w311_3,w311_4,w311_5,w311_6,w311_7,w311_8,w311_9,w311_10,w311_11]
private theorem cov311 : dfaShardWords suffix311 6 = bucket311 := by decide +kernel
theorem close311 (v : List Int) (hv : v ∈ dfaShardWords suffix311 6) : ClosedSkeleton12 v := by
  rw [cov311] at hv
  simp only [bucket311,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k311_0
  · exact hv.symm ▸ k311_1
  · exact hv.symm ▸ k311_2
  · exact hv.symm ▸ k311_3
  · exact hv.symm ▸ k311_4
  · exact hv.symm ▸ k311_5
  · exact hv.symm ▸ k311_6
  · exact hv.symm ▸ k311_7
  · exact hv.symm ▸ k311_8
  · exact hv.symm ▸ k311_9
  · exact hv.symm ▸ k311_10
  · exact hv.symm ▸ k311_11
#print axioms close311
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix312 : List Int := [-1,6,1,6,1,1]
private def w312_0 : List Int := [-6,-1,6,6,-1,-1,-1,6,1,6,1,1]
private theorem k312_0 : ClosedSkeleton12 w312_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_1 : List Int := [1,-6,-6,-1,-6,-1,-1,6,1,6,1,1]
private theorem k312_1 : ClosedSkeleton12 w312_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,6,1,6,1,1]
private theorem k312_2 : ClosedSkeleton12 w312_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_3 : List Int := [6,6,-1,-6,1,-6,-1,6,1,6,1,1]
private theorem k312_3 : ClosedSkeleton12 w312_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_4 : List Int := [1,1,6,1,-6,-6,-1,6,1,6,1,1]
private theorem k312_4 : ClosedSkeleton12 w312_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_5 : List Int := [-1,6,1,-6,-6,-6,-1,6,1,6,1,1]
private theorem k312_5 : ClosedSkeleton12 w312_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_6 : List Int := [-6,-1,-6,-1,-1,6,-1,6,1,6,1,1]
private theorem k312_6 : ClosedSkeleton12 w312_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w312_6 28 (by decide +kernel))
private def w312_7 : List Int := [6,6,-1,-6,1,6,-1,6,1,6,1,1]
private theorem k312_7 : ClosedSkeleton12 w312_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w312_8 : List Int := [1,1,6,1,6,6,-1,6,1,6,1,1]
private theorem k312_8 : ClosedSkeleton12 w312_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w312_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w312_8 28 (by decide +kernel))
private def w312_9 : List Int := [-1,6,1,6,6,6,-1,6,1,6,1,1]
private theorem k312_9 : ClosedSkeleton12 w312_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket312 : List (List Int) := [w312_0,w312_1,w312_2,w312_3,w312_4,w312_5,w312_6,w312_7,w312_8,w312_9]
private theorem cov312 : dfaShardWords suffix312 6 = bucket312 := by decide +kernel
theorem close312 (v : List Int) (hv : v ∈ dfaShardWords suffix312 6) : ClosedSkeleton12 v := by
  rw [cov312] at hv
  simp only [bucket312,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k312_0
  · exact hv.symm ▸ k312_1
  · exact hv.symm ▸ k312_2
  · exact hv.symm ▸ k312_3
  · exact hv.symm ▸ k312_4
  · exact hv.symm ▸ k312_5
  · exact hv.symm ▸ k312_6
  · exact hv.symm ▸ k312_7
  · exact hv.symm ▸ k312_8
  · exact hv.symm ▸ k312_9
#print axioms close312
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix313 : List Int := [1,6,1,6,1,1]
private def w313_0 : List Int := [-6,-1,6,6,1,1,1,6,1,6,1,1]
private theorem k313_0 : ClosedSkeleton12 w313_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_1 : List Int := [-1,-6,-6,1,-6,1,1,6,1,6,1,1]
private theorem k313_1 : ClosedSkeleton12 w313_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_2 : List Int := [-1,-6,-6,1,6,1,1,6,1,6,1,1]
private theorem k313_2 : ClosedSkeleton12 w313_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_3 : List Int := [6,1,6,-1,-1,-6,1,6,1,6,1,1]
private theorem k313_3 : ClosedSkeleton12 w313_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_4 : List Int := [-6,-6,1,6,1,-6,1,6,1,6,1,1]
private theorem k313_4 : ClosedSkeleton12 w313_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_5 : List Int := [-1,6,-1,-6,-6,-6,1,6,1,6,1,1]
private theorem k313_5 : ClosedSkeleton12 w313_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_6 : List Int := [6,1,-6,-1,-1,6,1,6,1,6,1,1]
private theorem k313_6 : ClosedSkeleton12 w313_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_7 : List Int := [6,6,1,-6,-1,6,1,6,1,6,1,1]
private theorem k313_7 : ClosedSkeleton12 w313_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_8 : List Int := [-6,1,-6,1,1,6,1,6,1,6,1,1]
private theorem k313_8 : ClosedSkeleton12 w313_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_9 : List Int := [-6,-6,1,-6,1,6,1,6,1,6,1,1]
private theorem k313_9 : ClosedSkeleton12 w313_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w313_10 : List Int := [-1,-1,6,-1,6,6,1,6,1,6,1,1]
private theorem k313_10 : ClosedSkeleton12 w313_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w313_10 10 gates3 roots3) links3 = false
    have hp : readPairs w313_10 10 gates3 roots3 = [(code 11,code 7),(code 6,code 19),(code 59,code 40),(code 19,code 31),(code 51,code 51),(code 13,code 59),(code 41,code 1),(code 28,code 4),(code 11,code 7),(code 4,code 25),(code 22,code 22),(code 43,code 11),(code 59,code 40),(code 37,code 39),(code 41,code 1),(code 39,code 36),(code 5,code 5),(code 30,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w313_10 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w313_10 22 gates3 roots3) links3 = false
    have hp : readPairs w313_10 22 gates3 roots3 = [(code 47,code 7),(code 36,code 23),(code 40,code 40),(code 13,code 40),(code 50,code 51),(code 50,code 0),(code 8,code 1),(code 31,code 44),(code 7,code 7),(code 43,code 7),(code 46,code 22),(code 46,code 0),(code 53,code 40),(code 25,code 57),(code 1,code 1),(code 30,code 1),(code 32,code 5),(code 32,code 0)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_10 28 (by decide +kernel))
private def w313_11 : List Int := [-1,6,-1,6,6,6,1,6,1,6,1,1]
private theorem k313_11 : ClosedSkeleton12 w313_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w313_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w313_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w313_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w313_11 28 (by decide +kernel))
def bucket313 : List (List Int) := [w313_0,w313_1,w313_2,w313_3,w313_4,w313_5,w313_6,w313_7,w313_8,w313_9,w313_10,w313_11]
private theorem cov313 : dfaShardWords suffix313 6 = bucket313 := by decide +kernel
theorem close313 (v : List Int) (hv : v ∈ dfaShardWords suffix313 6) : ClosedSkeleton12 v := by
  rw [cov313] at hv
  simp only [bucket313,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k313_0
  · exact hv.symm ▸ k313_1
  · exact hv.symm ▸ k313_2
  · exact hv.symm ▸ k313_3
  · exact hv.symm ▸ k313_4
  · exact hv.symm ▸ k313_5
  · exact hv.symm ▸ k313_6
  · exact hv.symm ▸ k313_7
  · exact hv.symm ▸ k313_8
  · exact hv.symm ▸ k313_9
  · exact hv.symm ▸ k313_10
  · exact hv.symm ▸ k313_11
#print axioms close313
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix314 : List Int := [6,6,1,6,1,1]
private def w314_0 : List Int := [6,-1,-6,1,-6,-1,6,6,1,6,1,1]
private theorem k314_0 : ClosedSkeleton12 w314_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_1 : List Int := [6,-1,6,1,-6,-1,6,6,1,6,1,1]
private theorem k314_1 : ClosedSkeleton12 w314_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_2 : List Int := [-1,-6,-1,-1,6,-1,6,6,1,6,1,1]
private theorem k314_2 : ClosedSkeleton12 w314_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_3 : List Int := [6,1,6,-1,-6,1,6,6,1,6,1,1]
private theorem k314_3 : ClosedSkeleton12 w314_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_4 : List Int := [1,-6,-1,-1,6,1,6,6,1,6,1,1]
private theorem k314_4 : ClosedSkeleton12 w314_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_5 : List Int := [1,-6,1,1,6,1,6,6,1,6,1,1]
private theorem k314_5 : ClosedSkeleton12 w314_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w314_6 : List Int := [-6,-1,-1,-1,-1,6,6,6,1,6,1,1]
private theorem k314_6 : ClosedSkeleton12 w314_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket314 : List (List Int) := [w314_0,w314_1,w314_2,w314_3,w314_4,w314_5,w314_6]
private theorem cov314 : dfaShardWords suffix314 6 = bucket314 := by decide +kernel
theorem close314 (v : List Int) (hv : v ∈ dfaShardWords suffix314 6) : ClosedSkeleton12 v := by
  rw [cov314] at hv
  simp only [bucket314,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k314_0
  · exact hv.symm ▸ k314_1
  · exact hv.symm ▸ k314_2
  · exact hv.symm ▸ k314_3
  · exact hv.symm ▸ k314_4
  · exact hv.symm ▸ k314_5
  · exact hv.symm ▸ k314_6
#print axioms close314
end AK3.Cost13.Batch
