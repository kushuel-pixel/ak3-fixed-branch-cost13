import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix896 : List Int := [-6,-6,-1,-1,6,6]
private def w896_0 : List Int := [-6,-6,1,-6,-1,-1,-6,-6,-1,-1,6,6]
private theorem k896_0 : ClosedSkeleton12 w896_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_1 : List Int := [1,1,-6,-1,-6,-1,-6,-6,-1,-1,6,6]
private theorem k896_1 : ClosedSkeleton12 w896_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_2 : List Int := [-1,-6,-1,6,6,-1,-6,-6,-1,-1,6,6]
private theorem k896_2 : ClosedSkeleton12 w896_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_3 : List Int := [6,6,1,-6,1,1,-6,-6,-1,-1,6,6]
private theorem k896_3 : ClosedSkeleton12 w896_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_4 : List Int := [1,6,1,-6,-6,1,-6,-6,-1,-1,6,6]
private theorem k896_4 : ClosedSkeleton12 w896_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_5 : List Int := [-1,-1,6,1,6,1,-6,-6,-1,-1,6,6]
private theorem k896_5 : ClosedSkeleton12 w896_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_5 28 (by decide +kernel))
private def w896_6 : List Int := [-6,1,1,-6,-1,-6,-6,-6,-1,-1,6,6]
private theorem k896_6 : ClosedSkeleton12 w896_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_7 : List Int := [1,1,-6,-6,-1,-6,-6,-6,-1,-1,6,6]
private theorem k896_7 : ClosedSkeleton12 w896_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_8 : List Int := [-1,-6,-6,1,1,-6,-6,-6,-1,-1,6,6]
private theorem k896_8 : ClosedSkeleton12 w896_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_8 28 (by decide +kernel))
private def w896_9 : List Int := [1,6,1,1,-6,-6,-6,-6,-1,-1,6,6]
private theorem k896_9 : ClosedSkeleton12 w896_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w896_10 : List Int := [6,1,6,1,-6,-6,-6,-6,-1,-1,6,6]
private theorem k896_10 : ClosedSkeleton12 w896_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w896_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w896_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w896_10 28 (by decide +kernel))
def bucket896 : List (List Int) := [w896_0,w896_1,w896_2,w896_3,w896_4,w896_5,w896_6,w896_7,w896_8,w896_9,w896_10]
private theorem cov896 : dfaShardWords suffix896 6 = bucket896 := by decide +kernel
theorem close896 (v : List Int) (hv : v ∈ dfaShardWords suffix896 6) : ClosedSkeleton12 v := by
  rw [cov896] at hv
  simp only [bucket896,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k896_0
  · exact hv.symm ▸ k896_1
  · exact hv.symm ▸ k896_2
  · exact hv.symm ▸ k896_3
  · exact hv.symm ▸ k896_4
  · exact hv.symm ▸ k896_5
  · exact hv.symm ▸ k896_6
  · exact hv.symm ▸ k896_7
  · exact hv.symm ▸ k896_8
  · exact hv.symm ▸ k896_9
  · exact hv.symm ▸ k896_10
#print axioms close896
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix897 : List Int := [-1,6,-1,-1,6,6]
private def w897_0 : List Int := [6,-1,-6,-1,-6,-1,-1,6,-1,-1,6,6]
private theorem k897_0 : ClosedSkeleton12 w897_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_1 : List Int := [6,-1,6,-1,-6,-1,-1,6,-1,-1,6,6]
private theorem k897_1 : ClosedSkeleton12 w897_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_1 28 (by decide +kernel))
private def w897_2 : List Int := [1,6,-1,-1,6,-1,-1,6,-1,-1,6,6]
private theorem k897_2 : ClosedSkeleton12 w897_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_3 : List Int := [-6,-6,1,6,6,-1,-1,6,-1,-1,6,6]
private theorem k897_3 : ClosedSkeleton12 w897_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_4 : List Int := [-6,1,1,1,1,-6,-1,6,-1,-1,6,6]
private theorem k897_4 : ClosedSkeleton12 w897_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_5 : List Int := [1,1,-6,1,1,-6,-1,6,-1,-1,6,6]
private theorem k897_5 : ClosedSkeleton12 w897_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_6 : List Int := [-6,1,-6,-6,-1,6,-1,6,-1,-1,6,6]
private theorem k897_6 : ClosedSkeleton12 w897_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_7 : List Int := [-1,-6,-1,6,-1,6,-1,6,-1,-1,6,6]
private theorem k897_7 : ClosedSkeleton12 w897_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_8 : List Int := [-6,1,-6,-6,1,6,-1,6,-1,-1,6,6]
private theorem k897_8 : ClosedSkeleton12 w897_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_9 : List Int := [-1,-6,-1,6,1,6,-1,6,-1,-1,6,6]
private theorem k897_9 : ClosedSkeleton12 w897_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_9 28 (by decide +kernel))
private def w897_10 : List Int := [6,6,-1,-1,6,6,-1,6,-1,-1,6,6]
private theorem k897_10 : ClosedSkeleton12 w897_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w897_11 : List Int := [-1,6,6,-1,6,6,-1,6,-1,-1,6,6]
private theorem k897_11 : ClosedSkeleton12 w897_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w897_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w897_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w897_11 28 (by decide +kernel))
def bucket897 : List (List Int) := [w897_0,w897_1,w897_2,w897_3,w897_4,w897_5,w897_6,w897_7,w897_8,w897_9,w897_10,w897_11]
private theorem cov897 : dfaShardWords suffix897 6 = bucket897 := by decide +kernel
theorem close897 (v : List Int) (hv : v ∈ dfaShardWords suffix897 6) : ClosedSkeleton12 v := by
  rw [cov897] at hv
  simp only [bucket897,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k897_0
  · exact hv.symm ▸ k897_1
  · exact hv.symm ▸ k897_2
  · exact hv.symm ▸ k897_3
  · exact hv.symm ▸ k897_4
  · exact hv.symm ▸ k897_5
  · exact hv.symm ▸ k897_6
  · exact hv.symm ▸ k897_7
  · exact hv.symm ▸ k897_8
  · exact hv.symm ▸ k897_9
  · exact hv.symm ▸ k897_10
  · exact hv.symm ▸ k897_11
#print axioms close897
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix898 : List Int := [1,6,-1,-1,6,6]
private def w898_0 : List Int := [-1,-6,1,1,-6,1,1,6,-1,-1,6,6]
private theorem k898_0 : ClosedSkeleton12 w898_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_1 : List Int := [-6,1,6,-1,6,1,1,6,-1,-1,6,6]
private theorem k898_1 : ClosedSkeleton12 w898_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_2 : List Int := [-6,1,6,1,6,1,1,6,-1,-1,6,6]
private theorem k898_2 : ClosedSkeleton12 w898_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_2 28 (by decide +kernel))
private def w898_3 : List Int := [6,6,1,6,6,1,1,6,-1,-1,6,6]
private theorem k898_3 : ClosedSkeleton12 w898_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_4 : List Int := [6,-1,-6,-6,-1,-6,1,6,-1,-1,6,6]
private theorem k898_4 : ClosedSkeleton12 w898_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_5 : List Int := [6,-1,6,6,-1,-6,1,6,-1,-1,6,6]
private theorem k898_5 : ClosedSkeleton12 w898_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_6 : List Int := [6,1,1,1,1,-6,1,6,-1,-1,6,6]
private theorem k898_6 : ClosedSkeleton12 w898_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w898_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_6 28 (by decide +kernel))
private def w898_7 : List Int := [-1,-6,1,-6,1,-6,1,6,-1,-1,6,6]
private theorem k898_7 : ClosedSkeleton12 w898_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_8 : List Int := [1,-6,-6,1,-6,-6,1,6,-1,-1,6,6]
private theorem k898_8 : ClosedSkeleton12 w898_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_9 : List Int := [-1,-1,6,-1,-1,6,1,6,-1,-1,6,6]
private theorem k898_9 : ClosedSkeleton12 w898_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_9 28 (by decide +kernel))
private def w898_10 : List Int := [-1,6,-1,6,-1,6,1,6,-1,-1,6,6]
private theorem k898_10 : ClosedSkeleton12 w898_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w898_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_10 28 (by decide +kernel))
private def w898_11 : List Int := [1,-6,-1,-6,1,6,1,6,-1,-1,6,6]
private theorem k898_11 : ClosedSkeleton12 w898_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w898_12 : List Int := [1,-6,1,-6,1,6,1,6,-1,-1,6,6]
private theorem k898_12 : ClosedSkeleton12 w898_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w898_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w898_12 28 (by decide +kernel))
private def w898_13 : List Int := [-6,-6,-1,-1,6,6,1,6,-1,-1,6,6]
private theorem k898_13 : ClosedSkeleton12 w898_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket898 : List (List Int) := [w898_0,w898_1,w898_2,w898_3,w898_4,w898_5,w898_6,w898_7,w898_8,w898_9,w898_10,w898_11,w898_12,w898_13]
private theorem cov898 : dfaShardWords suffix898 6 = bucket898 := by decide +kernel
theorem close898 (v : List Int) (hv : v ∈ dfaShardWords suffix898 6) : ClosedSkeleton12 v := by
  rw [cov898] at hv
  simp only [bucket898,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k898_0
  · exact hv.symm ▸ k898_1
  · exact hv.symm ▸ k898_2
  · exact hv.symm ▸ k898_3
  · exact hv.symm ▸ k898_4
  · exact hv.symm ▸ k898_5
  · exact hv.symm ▸ k898_6
  · exact hv.symm ▸ k898_7
  · exact hv.symm ▸ k898_8
  · exact hv.symm ▸ k898_9
  · exact hv.symm ▸ k898_10
  · exact hv.symm ▸ k898_11
  · exact hv.symm ▸ k898_12
  · exact hv.symm ▸ k898_13
#print axioms close898
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix899 : List Int := [6,6,-1,-1,6,6]
private def w899_0 : List Int := [1,6,-1,-1,-1,-1,6,6,-1,-1,6,6]
private theorem k899_0 : ClosedSkeleton12 w899_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_1 : List Int := [-6,-6,1,6,-1,-1,6,6,-1,-1,6,6]
private theorem k899_1 : ClosedSkeleton12 w899_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_2 : List Int := [-1,-1,-6,-1,-6,-1,6,6,-1,-1,6,6]
private theorem k899_2 : ClosedSkeleton12 w899_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_3 : List Int := [-1,-1,-6,1,-6,-1,6,6,-1,-1,6,6]
private theorem k899_3 : ClosedSkeleton12 w899_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_4 : List Int := [-6,-6,-6,1,6,-1,6,6,-1,-1,6,6]
private theorem k899_4 : ClosedSkeleton12 w899_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_5 : List Int := [6,6,6,1,6,-1,6,6,-1,-1,6,6]
private theorem k899_5 : ClosedSkeleton12 w899_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_6 : List Int := [1,-6,-1,6,6,-1,6,6,-1,-1,6,6]
private theorem k899_6 : ClosedSkeleton12 w899_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_7 : List Int := [1,-6,1,6,6,-1,6,6,-1,-1,6,6]
private theorem k899_7 : ClosedSkeleton12 w899_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_8 : List Int := [-6,1,1,-6,-1,6,6,6,-1,-1,6,6]
private theorem k899_8 : ClosedSkeleton12 w899_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_9 : List Int := [1,1,-6,-6,-1,6,6,6,-1,-1,6,6]
private theorem k899_9 : ClosedSkeleton12 w899_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_10 : List Int := [-1,-6,-6,1,1,6,6,6,-1,-1,6,6]
private theorem k899_10 : ClosedSkeleton12 w899_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_11 : List Int := [-6,1,-6,-1,6,6,6,6,-1,-1,6,6]
private theorem k899_11 : ClosedSkeleton12 w899_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w899_12 : List Int := [6,1,-6,1,6,6,6,6,-1,-1,6,6]
private theorem k899_12 : ClosedSkeleton12 w899_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket899 : List (List Int) := [w899_0,w899_1,w899_2,w899_3,w899_4,w899_5,w899_6,w899_7,w899_8,w899_9,w899_10,w899_11,w899_12]
private theorem cov899 : dfaShardWords suffix899 6 = bucket899 := by decide +kernel
theorem close899 (v : List Int) (hv : v ∈ dfaShardWords suffix899 6) : ClosedSkeleton12 v := by
  rw [cov899] at hv
  simp only [bucket899,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k899_0
  · exact hv.symm ▸ k899_1
  · exact hv.symm ▸ k899_2
  · exact hv.symm ▸ k899_3
  · exact hv.symm ▸ k899_4
  · exact hv.symm ▸ k899_5
  · exact hv.symm ▸ k899_6
  · exact hv.symm ▸ k899_7
  · exact hv.symm ▸ k899_8
  · exact hv.symm ▸ k899_9
  · exact hv.symm ▸ k899_10
  · exact hv.symm ▸ k899_11
  · exact hv.symm ▸ k899_12
#print axioms close899
end AK3.Cost13.Batch
