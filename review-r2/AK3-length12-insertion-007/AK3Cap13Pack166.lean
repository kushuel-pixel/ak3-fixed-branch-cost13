import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix667 : List Int := [-6,-1,6,-1,-6,-6]
private def w667_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,-1,6,-1,-6,-6]
private theorem k667_0 : ClosedSkeleton12 w667_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_1 : List Int := [-6,1,-6,-1,-6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_1 : ClosedSkeleton12 w667_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_2 : List Int := [6,1,-6,1,-6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_2 : ClosedSkeleton12 w667_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_3 : List Int := [-6,-1,-6,-1,6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_3 : ClosedSkeleton12 w667_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_3 28 (by decide +kernel))
private def w667_4 : List Int := [-1,6,1,1,6,-1,-6,-1,6,-1,-6,-6]
private theorem k667_4 : ClosedSkeleton12 w667_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_5 : List Int := [1,-6,-1,-1,-6,1,-6,-1,6,-1,-6,-6]
private theorem k667_5 : ClosedSkeleton12 w667_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_6 : List Int := [1,-6,1,1,-6,1,-6,-1,6,-1,-6,-6]
private theorem k667_6 : ClosedSkeleton12 w667_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_6 28 (by decide +kernel))
private def w667_7 : List Int := [-6,-1,6,-1,6,1,-6,-1,6,-1,-6,-6]
private theorem k667_7 : ClosedSkeleton12 w667_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w667_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_7 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w667_7 22 gates3 roots3) links3 = false
    have hp : readPairs w667_7 22 gates3 roots3 = [(code 51,code 47),(code 36,code 24),(code 59,code 30),(code 45,code 57),(code 10,code 11),(code 55,code 59),(code 22,code 8),(code 31,code 24),(code 11,code 13),(code 20,code 23),(code 2,code 41),(code 33,code 11),(code 5,code 53),(code 25,code 24),(code 41,code 43),(code 56,code 44),(code 52,code 59),(code 14,code 41)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w667_7 28 (by decide +kernel))
private def w667_8 : List Int := [1,6,6,6,6,1,-6,-1,6,-1,-6,-6]
private theorem k667_8 : ClosedSkeleton12 w667_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_9 : List Int := [-1,6,-1,-6,-1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_9 : ClosedSkeleton12 w667_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_10 : List Int := [1,6,-1,6,-1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_10 : ClosedSkeleton12 w667_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_11 : List Int := [-1,-6,-1,-6,1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_11 : ClosedSkeleton12 w667_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w667_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w667_11 28 (by decide +kernel))
private def w667_12 : List Int := [-6,1,6,6,1,-6,-6,-1,6,-1,-6,-6]
private theorem k667_12 : ClosedSkeleton12 w667_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w667_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,-1,6,-1,-6,-6]
private theorem k667_13 : ClosedSkeleton12 w667_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket667 : List (List Int) := [w667_0,w667_1,w667_2,w667_3,w667_4,w667_5,w667_6,w667_7,w667_8,w667_9,w667_10,w667_11,w667_12,w667_13]
private theorem cov667 : dfaShardWords suffix667 6 = bucket667 := by decide +kernel
theorem close667 (v : List Int) (hv : v ∈ dfaShardWords suffix667 6) : ClosedSkeleton12 v := by
  rw [cov667] at hv
  simp only [bucket667,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k667_0
  · exact hv.symm ▸ k667_1
  · exact hv.symm ▸ k667_2
  · exact hv.symm ▸ k667_3
  · exact hv.symm ▸ k667_4
  · exact hv.symm ▸ k667_5
  · exact hv.symm ▸ k667_6
  · exact hv.symm ▸ k667_7
  · exact hv.symm ▸ k667_8
  · exact hv.symm ▸ k667_9
  · exact hv.symm ▸ k667_10
  · exact hv.symm ▸ k667_11
  · exact hv.symm ▸ k667_12
  · exact hv.symm ▸ k667_13
#print axioms close667
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix668 : List Int := [6,-1,6,-1,-6,-6]
private def w668_0 : List Int := [-6,-1,-1,-6,-1,-1,6,-1,6,-1,-6,-6]
private theorem k668_0 : ClosedSkeleton12 w668_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_1 : List Int := [-6,-1,-6,-1,-6,-1,6,-1,6,-1,-6,-6]
private theorem k668_1 : ClosedSkeleton12 w668_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_2 : List Int := [-1,6,1,1,-6,-1,6,-1,6,-1,-6,-6]
private theorem k668_2 : ClosedSkeleton12 w668_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_3 : List Int := [1,6,1,1,6,-1,6,-1,6,-1,-6,-6]
private theorem k668_3 : ClosedSkeleton12 w668_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_4 : List Int := [6,1,6,1,6,-1,6,-1,6,-1,-6,-6]
private theorem k668_4 : ClosedSkeleton12 w668_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_5 : List Int := [-1,-6,1,1,-6,1,6,-1,6,-1,-6,-6]
private theorem k668_5 : ClosedSkeleton12 w668_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_6 : List Int := [-6,1,6,-1,6,1,6,-1,6,-1,-6,-6]
private theorem k668_6 : ClosedSkeleton12 w668_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_7 : List Int := [-6,1,6,1,6,1,6,-1,6,-1,-6,-6]
private theorem k668_7 : ClosedSkeleton12 w668_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w668_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w668_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w668_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w668_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w668_7 28 (by decide +kernel))
private def w668_8 : List Int := [6,6,1,6,6,1,6,-1,6,-1,-6,-6]
private theorem k668_8 : ClosedSkeleton12 w668_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_9 : List Int := [-1,-1,6,-1,-1,6,6,-1,6,-1,-6,-6]
private theorem k668_9 : ClosedSkeleton12 w668_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_10 : List Int := [-1,6,-1,6,-1,6,6,-1,6,-1,-6,-6]
private theorem k668_10 : ClosedSkeleton12 w668_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_11 : List Int := [1,-6,-1,-6,1,6,6,-1,6,-1,-6,-6]
private theorem k668_11 : ClosedSkeleton12 w668_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_12 : List Int := [1,-6,1,-6,1,6,6,-1,6,-1,-6,-6]
private theorem k668_12 : ClosedSkeleton12 w668_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w668_13 : List Int := [-6,-6,-1,-1,6,6,6,-1,6,-1,-6,-6]
private theorem k668_13 : ClosedSkeleton12 w668_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket668 : List (List Int) := [w668_0,w668_1,w668_2,w668_3,w668_4,w668_5,w668_6,w668_7,w668_8,w668_9,w668_10,w668_11,w668_12,w668_13]
private theorem cov668 : dfaShardWords suffix668 6 = bucket668 := by decide +kernel
theorem close668 (v : List Int) (hv : v ∈ dfaShardWords suffix668 6) : ClosedSkeleton12 v := by
  rw [cov668] at hv
  simp only [bucket668,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k668_0
  · exact hv.symm ▸ k668_1
  · exact hv.symm ▸ k668_2
  · exact hv.symm ▸ k668_3
  · exact hv.symm ▸ k668_4
  · exact hv.symm ▸ k668_5
  · exact hv.symm ▸ k668_6
  · exact hv.symm ▸ k668_7
  · exact hv.symm ▸ k668_8
  · exact hv.symm ▸ k668_9
  · exact hv.symm ▸ k668_10
  · exact hv.symm ▸ k668_11
  · exact hv.symm ▸ k668_12
  · exact hv.symm ▸ k668_13
#print axioms close668
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix669 : List Int := [1,1,6,-1,-6,-6]
private def w669_0 : List Int := [6,-1,-6,-6,1,1,1,1,6,-1,-6,-6]
private theorem k669_0 : ClosedSkeleton12 w669_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_1 : List Int := [6,-1,6,6,1,1,1,1,6,-1,-6,-6]
private theorem k669_1 : ClosedSkeleton12 w669_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_2 : List Int := [-1,6,6,1,-6,1,1,1,6,-1,-6,-6]
private theorem k669_2 : ClosedSkeleton12 w669_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_3 : List Int := [-6,-6,-6,-6,-6,1,1,1,6,-1,-6,-6]
private theorem k669_3 : ClosedSkeleton12 w669_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w669_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_3 28 (by decide +kernel))
private def w669_4 : List Int := [-6,1,-6,-1,-1,6,1,1,6,-1,-6,-6]
private theorem k669_4 : ClosedSkeleton12 w669_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w669_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w669_4 28 (by decide +kernel))
private def w669_5 : List Int := [6,6,1,-6,1,6,1,1,6,-1,-6,-6]
private theorem k669_5 : ClosedSkeleton12 w669_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w669_6 : List Int := [-1,-1,6,1,6,6,1,1,6,-1,-6,-6]
private theorem k669_6 : ClosedSkeleton12 w669_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket669 : List (List Int) := [w669_0,w669_1,w669_2,w669_3,w669_4,w669_5,w669_6]
private theorem cov669 : dfaShardWords suffix669 6 = bucket669 := by decide +kernel
theorem close669 (v : List Int) (hv : v ∈ dfaShardWords suffix669 6) : ClosedSkeleton12 v := by
  rw [cov669] at hv
  simp only [bucket669,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k669_0
  · exact hv.symm ▸ k669_1
  · exact hv.symm ▸ k669_2
  · exact hv.symm ▸ k669_3
  · exact hv.symm ▸ k669_4
  · exact hv.symm ▸ k669_5
  · exact hv.symm ▸ k669_6
#print axioms close669
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix670 : List Int := [-6,1,6,-1,-6,-6]
private def w670_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,1,6,-1,-6,-6]
private theorem k670_0 : ClosedSkeleton12 w670_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_1 : ClosedSkeleton12 w670_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_1 28 (by decide +kernel))
private def w670_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_2 : ClosedSkeleton12 w670_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_3 : List Int := [1,1,1,-6,-6,-1,-6,1,6,-1,-6,-6]
private theorem k670_3 : ClosedSkeleton12 w670_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_4 : List Int := [-6,-1,6,1,6,-1,-6,1,6,-1,-6,-6]
private theorem k670_4 : ClosedSkeleton12 w670_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_5 : List Int := [6,6,6,6,1,1,-6,1,6,-1,-6,-6]
private theorem k670_5 : ClosedSkeleton12 w670_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_6 : List Int := [1,6,-1,-1,-6,1,-6,1,6,-1,-6,-6]
private theorem k670_6 : ClosedSkeleton12 w670_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_6 28 (by decide +kernel))
private def w670_7 : List Int := [-6,1,-6,1,6,1,-6,1,6,-1,-6,-6]
private theorem k670_7 : ClosedSkeleton12 w670_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_8 : List Int := [6,-1,-1,-1,-1,-6,-6,1,6,-1,-6,-6]
private theorem k670_8 : ClosedSkeleton12 w670_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_8 28 (by decide +kernel))
private def w670_9 : List Int := [-1,-6,1,-6,-1,-6,-6,1,6,-1,-6,-6]
private theorem k670_9 : ClosedSkeleton12 w670_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_10 : List Int := [1,6,1,-6,1,-6,-6,1,6,-1,-6,-6]
private theorem k670_10 : ClosedSkeleton12 w670_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_11 : List Int := [-6,-6,1,1,-6,-6,-6,1,6,-1,-6,-6]
private theorem k670_11 : ClosedSkeleton12 w670_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w670_12 : List Int := [6,1,1,-6,-6,-6,-6,1,6,-1,-6,-6]
private theorem k670_12 : ClosedSkeleton12 w670_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w670_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w670_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w670_12 28 (by decide +kernel))
def bucket670 : List (List Int) := [w670_0,w670_1,w670_2,w670_3,w670_4,w670_5,w670_6,w670_7,w670_8,w670_9,w670_10,w670_11,w670_12]
private theorem cov670 : dfaShardWords suffix670 6 = bucket670 := by decide +kernel
theorem close670 (v : List Int) (hv : v ∈ dfaShardWords suffix670 6) : ClosedSkeleton12 v := by
  rw [cov670] at hv
  simp only [bucket670,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k670_0
  · exact hv.symm ▸ k670_1
  · exact hv.symm ▸ k670_2
  · exact hv.symm ▸ k670_3
  · exact hv.symm ▸ k670_4
  · exact hv.symm ▸ k670_5
  · exact hv.symm ▸ k670_6
  · exact hv.symm ▸ k670_7
  · exact hv.symm ▸ k670_8
  · exact hv.symm ▸ k670_9
  · exact hv.symm ▸ k670_10
  · exact hv.symm ▸ k670_11
  · exact hv.symm ▸ k670_12
#print axioms close670
end AK3.Cost13.Batch
